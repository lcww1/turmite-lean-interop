module

public import TurmiteInterop.VisitCount

/-!
# Counting departures modulo the alphabet size from two snapshots

A list of distinct cells may contain several representatives of the same
drift class. It suffices to get membership right on the actual departures.
The board need not be blank, and the interval need not repeat.
-/
@[expose] public section
namespace TurmiteInterop.Itinerary.Residue
set_option autoImplicit false

variable {w : Word} {s : State} {N n : Nat} {v z : Cell}

/-- The sum of phases before reduction. -/
def total (w : Word) (s : State) (t : Nat) (sites : List Cell) : Nat :=
  (sites.map (ink w s t)).sum

theorem step_total (w : Word) (s : State) (t : Nat) {sites : List Cell}
    (nd : sites.Nodup) :
    total w s (t+1) sites % w.turns.length =
    (total w s t sites + if pos w s t ∈ sites then 1 else 0) % w.turns.length := by
  induction sites with
  | nil => simp [total]
  | cons a xs ih =>
    obtain ⟨away,tail⟩ := List.nodup_cons.mp nd
    specialize ih tail
    have cons (j : Nat) : total w s j (a::xs) = ink w s j a + total w s j xs := by
      simp [total]
    rw [cons,cons,next_ink,← Nat.add_mod_mod,ih,Nat.add_mod_mod]
    by_cases hit : a = pos w s t
    · have before : old w s t = ink w s t a := by rw [hit];rfl
      rw [ite_eq_left hit,before,ite_eq_right (hit ▸ away : pos w s t ∉ xs),
        ite_eq_left (List.mem_cons.mpr (Or.inl hit.symm)),Nat.mod_add_mod,Nat.add_right_comm]
      simp
    · rw [ite_eq_right hit,Nat.add_assoc]
      simp [Ne.symm hit]

/-- A finite list suffices if, within the departure block, a site
belongs to it exactly when its key is the chosen key. -/
theorem grouped {sites : List Cell} (nd : sites.Nodup)
    (cover : ∀ i < n, pos w s (N+i) ∈ sites ↔
        driftKey v (pos w s (N+i)) = driftKey v z) :
    total w s (N+n) sites % w.turns.length =
    (total w s N sites + ((block (pos w s) N n).map (driftKey v)).count (driftKey v z)) %
      w.turns.length := by
  induction n with
  | zero => simp [block]
  | succ k ih =>
    specialize ih (fun i hi => cover i (by omega))
    rw [Nat.add_succ,step_total w s _ nd,← Nat.mod_add_mod,ih,Nat.mod_add_mod,Nat.add_assoc,
      block_succ,List.map_cons,List.count_cons]
    simp [cover k (by omega)]

/-- A useful shortcut when the physical hull meets a class at most once. -/
theorem isolated (valid : Valid w s) (onlyHere : ∀ i < n,
    driftKey v (pos w s (N+i)) = driftKey v z → pos w s (N+i) = z) :
    ink w s (N+n) z = (ink w s N z +
      ((block (pos w s) N n).map (driftKey v)).count (driftKey v z)) % w.turns.length := by
  have h := grouped (sites:=[z]) (v:=v) (z:=z) (s:=s) (w:=w) (N:=N) (n:=n)
    (by simp) (fun i hi => by
      rw [List.mem_singleton]
      exact ⟨congrArg (driftKey v),onlyHere i hi⟩)
  have lt : ink w s (N+n) z < w.turns.length := valid_walk valid _ z
  simpa only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    Nat.mod_eq_of_lt lt] using h

end TurmiteInterop.Itinerary.Residue
