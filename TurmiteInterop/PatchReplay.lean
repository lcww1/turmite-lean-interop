module

public import TurmiteInterop.MovingReplay

/-!
# Exact checkpoints from changed tiles

A patch gives the final pose and new packed values only for the tiles
that changed since the preceding checkpoint. A zero entry clears a tile.
Keys must be strictly increasing and each value must differ from the old one.
Checking compares the entire reconstructed snapshot with moving replay.

`certify` returns the ordinary sparse segment. A chain can alternate patches
with full checkpoints to bound the cost of reconstructing earlier states.
-/
@[expose] public section
namespace TurmiteInterop.PatchReplay
open SparseReplay
set_option autoImplicit false

structure Patch where
  cell : Cell
  heading : Side
  writes : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Apply absolute tile values to the inherited backing trie. -/
def edit (b : Board) : List (Nat × Nat) → Board
  | [] => b
  | (i,v)::xs => edit (b.write i v) xs

def apply (a : Snapshot) (p : Patch) : Snapshot :=
  ⟨p.cell,p.heading,edit a.board p.writes⟩

/-- Check the lower bound and compare each tile to the original snapshot.
Advancing the lower bound rules out duplicate keys in a single pass. -/
def validFrom (b : Board) (lower : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (i,v)::xs =>
    decide (lower ≤ i) && decide (b.lookup i ≠ v) && validFrom b (i+1) xs

def valid (a : Snapshot) (p : Patch) : Bool := validFrom a.board 0 p.writes

/-- The expected endpoint includes all inherited tiles. -/
def check (f : Replay.Frame) (w : Word) (a : Snapshot) (n : Nat) (p : Patch) : Bool :=
  valid a p && MovingReplay.check f w a n (apply a p)

variable {f : Replay.Frame} {w : Word} {a : Snapshot} {n : Nat} {p : Patch}

theorem check_iff : check f w a n p = true ↔
    valid a p = true ∧ MovingReplay.run f w n a = some (apply a p) := by
  simp [check,MovingReplay.check]

/-- Successful patches compose via `SparseReplay.Segment.append`. -/
theorem certify (ok : check f w a n p = true) : Segment f w a (apply a p) n :=
  MovingReplay.certify (Bool.and_eq_true_iff.mp ok).2

private theorem edit_unlisted (b : Board) (xs : List (Nat × Nat)) (i : Nat)
    (absent : i ∉ xs.map Prod.fst) : (edit b xs).lookup i = b.lookup i := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,v⟩ := x
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    rw [edit,ih _ absent.2,Board.lookup_write,ite_eq_right absent.1]

/-- Unlisted keys are unchanged even for a malformed patch. -/
theorem lookup_unlisted (a : Snapshot) (p : Patch) (i : Nat)
    (absent : i ∉ p.writes.map Prod.fst) :
    (apply a p).board.lookup i = a.board.lookup i :=
  edit_unlisted a.board p.writes i absent

/-- Cell-level preservation on the whole lattice, including cells outside
the replay frame. -/
theorem read_unlisted (f : Replay.Frame) (a : Snapshot) (p : Patch) (z : Cell)
    (absent : tile f z ∉ p.writes.map Prod.fst) :
    SparseReplay.read f (apply a p).board z = SparseReplay.read f a.board z := by
  simp only [SparseReplay.read,lookup_unlisted a p _ absent]

theorem ink_unlisted (ok : check f w a n p = true) (z : Cell)
    (absent : tile f z ∉ p.writes.map Prod.fst) :
    ink w (SparseReplay.decode f a) n z = (SparseReplay.decode f a).symbols z := by
  rw [ink,(certify ok).destination]
  exact read_unlisted f a p z absent

private theorem validFrom_iff (b : Board) (lower : Nat) (xs : List (Nat × Nat)) :
    validFrom b lower xs = true ↔
      (∀ x ∈ xs, lower ≤ x.1) ∧ xs.Pairwise (fun x y => x.1 < y.1) ∧
      ∀ x ∈ xs, b.lookup x.1 ≠ x.2 := by
  induction xs generalizing lower with
  | nil => simp [validFrom]
  | cons x xs ih =>
    obtain ⟨i,v⟩ := x
    simp only [validFrom,Bool.and_eq_true_iff,decide_eq_true_eq,ih,
      List.forall_mem_cons,List.pairwise_cons]
    constructor
    · rintro ⟨⟨le,ne⟩,bound,order,diff⟩
      exact ⟨⟨le,fun x h => Nat.le_trans (Nat.le_succ_of_le le) (bound x h)⟩,
        ⟨bound,order⟩,ne,diff⟩
    · rintro ⟨⟨le,_⟩,⟨bound,order⟩,ne,diff⟩
      exact ⟨⟨le,ne⟩,bound,order,diff⟩

theorem valid_iff : valid a p = true ↔
    p.writes.Pairwise (fun x y => x.1 < y.1) ∧
    ∀ x ∈ p.writes, a.board.lookup x.1 ≠ x.2 := by
  simp [valid,validFrom_iff]

private theorem edit_listed (b : Board) (xs : List (Nat × Nat)) (i v : Nat)
    (ordered : xs.Pairwise (fun x y => x.1 < y.1)) (mem : (i,v) ∈ xs) :
    (edit b xs).lookup i = v := by
  induction xs generalizing b with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨lt,order⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp mem with eq | tail
    · subst x
      have absent : i ∉ xs.map Prod.fst := by
        intro h
        obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
        exact (Nat.ne_of_lt (lt y hy)) eq.symm
      rw [edit,edit_unlisted _ _ _ absent,Board.lookup_write,ite_eq_left rfl]
    · obtain ⟨j,t⟩ := x
      rw [edit]
      exact ih _ order tail

/-- The write list records exactly the changed tile values. In particular
a listed zero replaces a nonzero value. -/
theorem mem_iff (ok : valid a p = true) (i v : Nat) :
    (i,v) ∈ p.writes ↔ (apply a p).board.lookup i = v ∧ a.board.lookup i ≠ v := by
  obtain ⟨order,diff⟩ := valid_iff.mp ok
  constructor
  · intro mem
    exact ⟨edit_listed a.board p.writes i v order mem,diff (i,v) mem⟩
  · rintro ⟨now,ne⟩
    by_cases has : i ∈ p.writes.map Prod.fst
    · obtain ⟨⟨j,t⟩,h,rfl⟩ := List.mem_map.mp has
      have eq : t = v := (edit_listed a.board p.writes j t order h).symm.trans now
      rwa [← eq]
    · exact (ne ((lookup_unlisted a p i has).symm.trans now)).elim

/-- A fixed starting snapshot and a fixed endpoint determine at most one
valid patch, even if the starting trie has redundant zero branches. -/
theorem unique {q : Patch} (hp : valid a p = true) (hq : valid a q = true)
    (eq : apply a p = apply a q) : p = q := by
  have sp := (valid_iff.mp hp).1
  have sq := (valid_iff.mp hq).1
  have distinct {x y : Nat × Nat} (h : x.1 < y.1) : x ≠ y := by
    intro e
    subst y
    exact Nat.lt_irrefl _ h
  have same : p.writes = q.writes := by
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ lt gt => (Nat.lt_asymm lt gt).elim) sp sq
    apply (List.perm_ext_iff_of_nodup (sp.imp distinct) (sq.imp distinct)).mpr
    rintro ⟨i,v⟩
    rw [mem_iff hp,mem_iff hq,eq]
  have cell : p.cell = q.cell := congrArg Snapshot.cell eq
  have heading : p.heading = q.heading := congrArg Snapshot.heading eq
  cases p
  cases q
  exact Patch.mk.injEq .. |>.mpr ⟨cell,heading,same⟩

/-- Materialize the endpoint of consecutive patches without storing
a second copy of inherited tile values in each certificate. -/
def finish (a : Snapshot) : List Patch → Snapshot
  | [] => a
  | p::ps => finish (apply a p) ps

/-- Check every intermediate pose and every complete inherited board. -/
def chain (f : Replay.Frame) (w : Word) (a : Snapshot) (stride : Nat) : List Patch → Bool
  | [] => true
  | p::ps => check f w a stride p && chain f w (apply a p) stride ps

theorem chain_sound {stride : Nat} {xs : List Patch}
    (ok : chain f w a stride xs = true) :
    Segment f w a (finish a xs) (stride * xs.length) := by
  induction xs generalizing a with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,finish]
    exact ⟨rfl,fun _ hi => by omega⟩
  | cons p ps ih =>
    rw [chain,Bool.and_eq_true_iff] at ok
    rw [finish,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (certify ok.1).append (ih ok.2)

end TurmiteInterop.PatchReplay
