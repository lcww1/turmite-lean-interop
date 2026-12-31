module

public import TurmiteInterop.ExtremeVisits

/-! Detect first visits of the wrong parity and rule out the survival
of a saturated extremum after one more departure. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
set_option autoImplicit false

variable {w : Word} {z : Cell} {sx sy : Bool} {T k : Nat}

private theorem nondecreasing {a b : Nat} (le : a ≤ b) :
    rank (pos w blank) z a ≤ rank (pos w blank) z b := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; split <;> omega

/-- The parity test depends only on the first letter. It even works for
a constant word. The head must be here for the first time. -/
theorem new_head (enough : 3 ≤ T) (e : Extreme sx sy (Reached w T) z)
    (wrong : letter w 0 ≠ forcedTurn sx sy z) :
    pos w blank T = z ∧ ∀ j, j < T → pos w blank j ≠ z := by
  have zero : rank (pos w blank) z T = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro many
    obtain ⟨i,atZ,r⟩ := occurs_rank many
    have before : i < T := Nat.lt_of_not_ge fun h => by
      have := nondecreasing (w:=w) (z:=z) h
      omega
    have f := forced_before enough e.exposed i before atZ
    rw [read_rank (valid_blank w) rfl,atZ,r,show blank.symbols z = 0 from rfl,
        Nat.zero_add,Nat.zero_mod] at f
    exact wrong f
  constructor
  · exact Classical.byContradiction (fun off => (Nat.ne_of_gt (positive_rank e.1 off)) zero)
  · intro j lt hit
    have h := nondecreasing (w:=w) (z:=z) lt
    rw [rank,ite_eq_left hit.symm] at h
    omega

/-- From a snapshot with phase k at an extremum, any further departure
there precludes extremality in this order forever. Loss may occur earlier
if a different site dominates it first. -/
theorem FirstChange.lost (c : FirstChange w k) (e : Extreme sx sy (Reached w T) z)
    (full : ink w blank T z = k) {j : Nat} (after : T ≤ j) (hit : pos w blank j = z)
    {u : Nat} (later : j < u) : ¬ Exposed sx sy (Reached w u) z := by
  intro missing
  have bound := (c.local_count missing).2
  have initial := (c.local_count e.exposed).1.trans full
  have before := nondecreasing (w:=w) (z:=z) after
  have h := nondecreasing (w:=w) (z:=z) later
  rw [rank,ite_eq_left hit.symm] at h
  omega

/-- Extremality at two instants implies extremality in between, with no
assumptions on the turn word. -/
theorem Extreme.between {a b : Nat} (first : Extreme sx sy (Reached w a) z)
    (last : Extreme sx sy (Reached w b) z) (lo : a ≤ T) (hi : T ≤ b) :
    Extreme sx sy (Reached w T) z := by
  obtain ⟨⟨i,le,eq⟩,_⟩ := first
  refine ⟨⟨i,by omega,eq⟩,?_⟩
  rintro y ⟨j,h,hit⟩ d
  exact last.2 y ⟨j,by omega,hit⟩ d

end TurmiteInterop.Itinerary.Corner
