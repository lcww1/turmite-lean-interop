module

public import TurmiteInterop.TileSupport
public import TurmiteInterop.PatchReplay

/-!
# Constructing canonical patches

`diff a b` computes a patch directly from two snapshots with a shared
tile layout. The destination support supplies insertions and updates.
The source support supplies deletions, including tiles that have vanished
entirely. The keys are sorted only after unchanged values are discarded.

`valid_diff` and `lookup_diff` hold for every pair of snapshots.
`apply_diff` and `check_diff` require pruned boards because equality of
the full tries distinguishes redundant zero branches.
-/
@[expose] public section
namespace TurmiteInterop.PatchReplay
open SparseReplay
set_option autoImplicit false

/-- Insert a key in strictly increasing order. Structural recursion
keeps small patches reducible by `decide +kernel`. -/
def insertKey (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j::js =>
    if i < j then i::j::js
    else if i = j then j::js
    else j::insertKey i js

private theorem mem_insertKey (i k : Nat) (xs : List Nat) :
    k ∈ insertKey i xs ↔ k = i ∨ k ∈ xs := by
  induction xs with
  | nil => simp [insertKey]
  | cons j js ih =>
    rw [insertKey]
    split
    · simp
    · split
      · subst j
        simp
      · simp only [List.mem_cons,ih]
        exact or_left_comm

private theorem ordered_insert (i : Nat) {xs : List Nat}
    (h : xs.Pairwise (· < ·)) : (insertKey i xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertKey]
  | cons j js ih =>
    obtain ⟨lt,ordered⟩ := List.pairwise_cons.mp h
    rw [insertKey]
    split
    next ij =>
      refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨lt,ordered⟩⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | rest
      · exact ij
      · exact Nat.lt_trans ij (lt k rest)
    next =>
      split
      · exact List.pairwise_cons.mpr ⟨lt,ordered⟩
      · refine List.pairwise_cons.mpr ⟨?_,ih ordered⟩
        intro k hk
        rcases (mem_insertKey i k js).mp hk with rfl | rest
        · omega
        · exact lt k rest

/-- Sort only the changed keys. This takes at most quadratic time in
the number of changes and does not depend on the frame area. -/
def sortKeys : List Nat → List Nat
  | [] => []
  | i::xs => insertKey i (sortKeys xs)

private theorem mem_sortKeys (i : Nat) (xs : List Nat) :
    i ∈ sortKeys xs ↔ i ∈ xs := by
  induction xs with
  | nil => rfl
  | cons j js ih => rw [sortKeys,mem_insertKey,ih,List.mem_cons]

private theorem ordered_sortKeys (xs : List Nat) : (sortKeys xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [sortKeys]
  | cons i is ih => exact ordered_insert i ih

/-- The two lists are disjoint because destination values are nonzero
in the first list and zero in the second. -/
def changedKeys (a b : Board) : List Nat :=
  sortKeys ((b.support.filter fun i => decide (a.lookup i ≠ b.lookup i)) ++
    (a.support.filter fun i => decide (b.lookup i = 0)))

theorem mem_changedKeys (a b : Board) (i : Nat) :
    i ∈ changedKeys a b ↔ a.lookup i ≠ b.lookup i := by
  simp only [changedKeys,mem_sortKeys,List.mem_append,List.mem_filter,
    Board.mem_support,decide_eq_true_eq]
  omega

theorem sorted_changedKeys (a b : Board) :
    (changedKeys a b).Pairwise (fun i j => i < j) := ordered_sortKeys _

/-- Construct the endpoint pose and the strictly increasing list of
absolute replacement values, including zero for a deletion. -/
def diff (a b : Snapshot) : Patch :=
  ⟨b.cell,b.heading,(changedKeys a.board b.board).map fun i => (i,b.board.lookup i)⟩

theorem valid_diff (a b : Snapshot) : valid a (diff a b) = true := by
  apply valid_iff.mpr
  constructor
  · exact List.pairwise_map.mpr (sorted_changedKeys a.board b.board)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (mem_changedKeys _ _ _).mp hi

theorem lookup_diff (a b : Snapshot) (i : Nat) :
    (apply a (diff a b)).board.lookup i = b.board.lookup i := by
  by_cases h : a.board.lookup i = b.board.lookup i
  · have absent : i ∉ (diff a b).writes.map Prod.fst := by
      simp [diff,List.map_map,Function.comp_def,mem_changedKeys,h]
    exact (lookup_unlisted a _ i absent).trans h
  · have mem : (i,b.board.lookup i) ∈ (diff a b).writes :=
      List.mem_map.mpr ⟨i,(mem_changedKeys _ _ i).mpr h,rfl⟩
    exact ((mem_iff (valid_diff a b) _ _).mp mem).1

private theorem edit_pruned {b : Board} (h : b.Pruned) (xs : List (Nat × Nat)) :
    (edit b xs).Pruned := by
  induction xs generalizing b with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨i,v⟩ := x
    exact ih (Board.write_pruned h i v)

variable {a b : Snapshot}

theorem apply_pruned (ha : a.board.Pruned) (p : Patch) : (apply a p).board.Pruned :=
  edit_pruned ha p.writes

theorem apply_diff (ha : a.board.Pruned) (hb : b.board.Pruned) : apply a (diff a b) = b := by
  have eq := Board.ext_lookup (apply_pruned ha (diff a b)) hb (lookup_diff a b)
  exact congrArg (fun t => Snapshot.mk b.cell b.heading t) eq

/-- Recover a valid patch exactly from the snapshots it connects. -/
theorem diff_apply (ha : a.board.Pruned) {p : Patch} (ok : valid a p = true) :
    diff a (apply a p) = p :=
  unique (valid_diff _ _) ok (apply_diff ha (apply_pruned ha p))

/-- Replacing a pruned target snapshot by its patch preserves both
acceptance and rejection. -/
theorem check_diff (f : Replay.Frame) (w : Word) (n : Nat) (ha : a.board.Pruned)
    (hb : b.board.Pruned) :
    check f w a n (diff a b) = MovingReplay.check f w a n b := by
  simp [check,valid_diff,apply_diff ha hb]

/-- Any successful moving replay from a pruned board provides a checked
patch without a separate pruning hypothesis on its endpoint. -/
theorem check_diff_of_run {f : Replay.Frame} {w : Word} {n : Nat}
    (ha : a.board.Pruned) (ok : MovingReplay.run f w n a = some b) :
    check f w a n (diff a b) = true := by
  have hb := run_pruned ha ((MovingReplay.run_eq f w n a).symm.trans ok)
  rw [check_diff f w n ha hb]
  simp [MovingReplay.check,ok]

end TurmiteInterop.PatchReplay
