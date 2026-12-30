module

public import TurmiteInterop.CheckpointReplay

/-! A restricted placement problem with two costs. The first cost is
the number of packed tile values supplied. The second is the number
of relative checkpoints. Timings and literal byte lengths are separate. -/
@[expose] public section
namespace TurmiteInterop.CheckpointReplay
open SparseReplay
set_option autoImplicit false

/-- True denotes a full endpoint. A patch must be followed by a full one. -/
inductive Legal : List Bool → Prop where
  | nil : Legal []
  | full {xs} : Legal xs → Legal (true :: xs)
  | pair {xs} : Legal xs → Legal (false :: true :: xs)

/-- Exhaustive for short lists. Each choice leaves one or two fewer slots. -/
def options : Nat → List (List Bool)
  | 0 => [[]]
  | 1 => [[true]]
  | n+2 => (options (n+1)).map (true :: ·) ++ (options n).map (false :: true :: ·)

theorem includes {xs : List Bool} (h : Legal xs) : xs ∈ options xs.length := by
  induction h with
  | nil => simp [options]
  | @full xs h ih =>
    cases xs with
    | nil => simp [options]
    | cons x xs =>
      rw [List.length_cons,List.length_cons,options]
      exact List.mem_append_left _ (List.mem_map_of_mem ih)
  | pair h ih =>
    rw [List.length_cons,List.length_cons,options]
    exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem legal_of_mem {n : Nat} {xs : List Bool} (h : xs ∈ options n) : Legal xs := by
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    match n with
    | 0 => simp [options] at h; subst xs; exact .nil
    | 1 => simp [options] at h; subst xs; exact .full .nil
    | n+2 =>
      rw [options,List.mem_append,List.mem_map,List.mem_map] at h
      rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
      · exact .full (ih (n+1) (by omega) hx)
      · exact .pair (ih n (by omega) hx)

/-- Changed values include deletions. Full snapshots count occupied keys. -/
def prices (a : Snapshot) : List Checkpoint → List (Nat × Nat)
  | [] => []
  | c::cs =>
    let b := nextState a c
    ((PatchReplay.diff a b).writes.length,b.board.occupied) :: prices b cs

def layout (cs : List Checkpoint) : List Bool :=
  cs.map fun c => match c with | .full _ => true | .patch _ => false

def charge (costs : List (Nat × Nat)) (xs : List Bool) : Nat :=
  (costs.zipWith (fun pair keep => if keep then pair.2 else pair.1) xs).sum

def patches (xs : List Bool) : Nat := xs.count false

/-- Packed values first. On equal tile counts prefer fewer patches. -/
def noWorse (costs : List (Nat × Nat)) (xs ys : List Bool) : Bool :=
  decide (charge costs xs < charge costs ys ∨
    (charge costs xs = charge costs ys ∧ patches xs ≤ patches ys))

def optimal (costs : List (Nat × Nat)) (xs : List Bool) : Bool :=
  decide (xs ∈ options costs.length) && (options costs.length).all (noWorse costs xs)

theorem optimal_sound {costs : List (Nat × Nat)} {xs : List Bool}
    (ok : optimal costs xs = true) :
    Legal xs ∧ ∀ ys, Legal ys → ys.length = costs.length →
      charge costs xs ≤ charge costs ys ∧
      (charge costs xs = charge costs ys → patches xs ≤ patches ys) := by
  obtain ⟨mem,best⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨legal_of_mem (of_decide_eq_true mem),?_⟩
  intro ys legal len
  have h := of_decide_eq_true (List.all_eq_true.mp best ys (len ▸ includes legal))
  omega

end TurmiteInterop.CheckpointReplay
