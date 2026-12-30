import Corner.Reduction
import Corner.Turns
import TurmiteInterop.PathSpectrum

/-! Use a classified blank path to recover the allowed lags, and a
one-step pose discrepancy to recover the exact times at every lag. -/
namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

def Allowed (p : Nat) (d : Cell) (q : Nat) (v : Cell) : Prop :=
  ∃ m : Nat, 0 < m ∧ q = p*m ∧ v = TurmiteInterop.Itinerary.scale d m

section
variable {b : Zone} {A T p q m : Nat} {v : Cell} {f : Bool}

/-- Bridge back to the general spectrum theorem, retaining both
coordinates of the displacement and the least position lag. -/
theorem Classified.allowed (c : Classified b TurmiteInterop.blank A p m f)
    (pos : 0 < q) (path : Translation.Positions b.word v q T) : Allowed p b.drift q v := by
  obtain ⟨plan,_,hp,hd,_⟩ := c.visits
  rw [← hp,← hd]
  apply plan.multiples pos (B := T)
  intro t ht
  have state (j : Nat) : TurmiteInterop.walk (ant b) TurmiteInterop.blank j =
      PowerTransfer.state (orbit b.word j) := by
    change TurmiteInterop.walk (PowerTransfer.word b.word) (PowerTransfer.state blank) j = _
    rw [PowerTransfer.walk_eq,Memory.walk_blank]
  simpa only [TurmiteInterop.pos,state,PowerTransfer.state,TurmiteInterop.shift,shift,
    Int.natCast_one,Int.one_mul] using path t ht
end

namespace Translation
structure Join (w : Word) (d : Cell) (p A : Nat) : Prop where
  positive : 0 < p
  moves : d ≠ (0,0)
  only : ∀ {T q v}, 0 < q → Positions w v q T → Allowed p d q v
  before : (orbit w (A-1+p)).cell ≠ shift d 1 (orbit w (A-1)).cell
  aligned : (orbit w (A+p)).cell = shift d 1 (orbit w A).cell
  opposite : (orbit w (A+p)).heading ≠ (orbit w A).heading
  events : Events w d p (A+1)

namespace Join
open TurmiteInterop.Itinerary (scale)
variable {w : Word} {A T p q : Nat} {d v : Cell} (c : Join w d p A)
include c
attribute [local irreducible] orbit

theorem events_iff (S : Nat) : Events w d p S ↔ A+1 ≤ S := by
  constructor
  · intro h
    by_cases early : S ≤ A
    · exact False.elim (c.opposite (congrArg Reading.heading (h A early)))
    omega
  · exact fun h t ht => c.events t (by omega)

theorem positions_iff (S : Nat) : Positions w d p S ↔ A ≤ S := by
  constructor
  · intro h
    by_cases early : S ≤ A-1
    · exact False.elim (c.before (h _ early))
    omega
  · intro start t ht
    by_cases early : t = A
    · subst t; exact c.aligned
    exact congrArg Reading.cell (c.events t (by omega))

theorem position_lags (pos : 0 < q) :
    Positions w v q T ↔ A ≤ T ∧ Allowed p d q v := by
  constructor
  · intro h
    exact ⟨(any_position_iff c.positive c.positions_iff T).mp ⟨q,v,pos,h⟩,c.only pos h⟩
  · rintro ⟨lo,m,_,rfl,rfl⟩ t ht
    exact (iterated_drift (f := fun i => (orbit w i).cell)
      ((c.positions_iff T).mpr lo) t ht m).trans (by simp [shift,scale])

theorem event_lags (pos : 0 < q) :
    Events w v q T ↔ A+1 ≤ T ∧ Allowed p d q v := by
  constructor
  · intro h
    exact ⟨(any_event_iff c.positive c.events_iff T).mp ⟨q,v,pos,h⟩,
      c.only pos (T := T) (fun t ht => congrArg Reading.cell (h t ht))⟩
  · rintro ⟨lo,m,_,rfl,rfl⟩ t ht
    exact (repeat_observe ((c.events_iff T).mpr lo) t ht m).trans
      (by simp [translate,shift,scale])

theorem pose_lags (pos : 0 < q) :
    Poses w v q T ↔ A+1 ≤ T ∧ Allowed p d q v := by
  constructor
  · intro h
    have fixed (S) : Poses w d p S ↔ A+1 ≤ S := by
      constructor
      · intro g
        by_cases early : S ≤ A
        · exact False.elim (c.opposite (g A early).2)
        omega
      · intro g t ht
        have e := c.events t (by omega)
        exact ⟨congrArg Reading.cell e,congrArg Reading.heading e⟩
    exact ⟨(any_pose_iff c.positive fixed T).mp ⟨q,v,pos,h⟩,
      c.only pos (T := T) (fun t ht => (h t ht).1)⟩
  · intro h t ht
    have e := (c.event_lags pos).mpr h t ht
    exact ⟨congrArg Reading.cell e,congrArg Reading.heading e⟩

theorem turn_lags (pos : 0 < q) :
    (∀ t, T ≤ t → relativeTurn w (t+q) = relativeTurn w t) ↔ A+1 ≤ T ∧ p ∣ q := by
  rw [TurnGeometry.turns_iff_pose c.moves ((c.positions_iff A).mpr (by omega))]
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨lo,m,_,rfl,_⟩ := (c.pose_lags pos).mp (show Poses w v q T from h)
    exact ⟨lo,m,rfl⟩
  · rintro ⟨lo,m,rfl⟩
    have hm : 0 < m := Nat.pos_of_mul_pos_left pos
    exact ⟨scale d m,(c.pose_lags pos).mpr ⟨lo,m,hm,rfl,rfl⟩⟩

end Join
end Translation
end AtlasFrontier
