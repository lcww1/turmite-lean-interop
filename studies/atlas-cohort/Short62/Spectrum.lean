import Short62.Proof

/-! Read off the exact clocks and admissible lags of any checked claim.
The existence of some rectangular lag is equivalent to success at the
least lag. This does not require success at every multiple. -/

namespace AtlasFrontier.Short62.Proved
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure TurmiteInterop.Itinerary
set_option autoImplicit false
attribute [local irreducible] orbit
variable {c : Claim} (e : Proved c) {S q : Nat} {v : Cell}
include e

theorem positions (pos : 0 < q) :
    Translation.Positions c.word v q S ↔ c.pos ≤ S ∧ Allowed c.lag c.drift q v := by
  have base := (e.boundary.onsets e.events).1
  constructor
  · intro tr
    exact ⟨(any_position_iff e.positive base S).mp ⟨q,v,pos,tr⟩,e.classified.allowed pos tr⟩
  · rintro ⟨lo,m,_,rfl,rfl⟩ t ht
    exact (iterated_drift (f := fun i => (orbit c.word i).cell)
      ((base S).mpr lo) t ht m).trans (by simp [shift,scale,Claim.drift])

theorem poses (pos : 0 < q) :
    Translation.Poses c.word v q S ↔ c.pos+1 ≤ S ∧ Allowed c.lag c.drift q v := by
  have base := (e.boundary.onsets e.events).2.1
  constructor
  · intro tr
    exact ⟨(any_pose_iff e.positive base S).mp ⟨q,v,pos,tr⟩,
      e.classified.allowed pos (T := S) (fun t ht => (tr t ht).1)⟩
  · rintro ⟨lo,h⟩ t ht
    refine ⟨(e.positions pos).mpr ⟨by omega,h⟩ t ht,?_⟩
    obtain ⟨m,_,rfl,_⟩ := h
    exact repeat_eq (T := S) (f := fun i => (orbit c.word i).heading)
      (fun i hi => ((base S).mpr lo i hi).2) t ht m

theorem turns (pos : 0 < q) :
    (∀ t, S ≤ t → relativeTurn c.word (t+q) = relativeTurn c.word t) ↔
    c.pos+1 ≤ S ∧ c.lag ∣ q := by
  have base : Translation.Positions c.word c.drift c.lag c.pos :=
    ((e.boundary.onsets e.events).1 _).mpr (Nat.le_refl _)
  rw [TurnGeometry.turns_iff_pose e.moves base]
  constructor
  · rintro ⟨v,tr⟩
    obtain ⟨lo,m,_,rfl,_⟩ := (e.poses pos).mp (show Translation.Poses c.word v q S from tr)
    exact ⟨lo,m,rfl⟩
  · rintro ⟨lo,m,rfl⟩
    exact ⟨scale c.drift m,(e.poses pos).mpr ⟨lo,m,Nat.pos_of_mul_pos_left pos,rfl,rfl⟩⟩

theorem observations (pos : 0 < q) :
    Translation.Events c.word v q S ↔ c.obs ≤ S ∧ Allowed c.lag c.drift q v := by
  have base := (e.boundary.onsets e.events).2.2
  constructor
  · intro tr
    exact ⟨(any_event_iff e.positive base S).mp ⟨q,v,pos,tr⟩,
      e.classified.allowed pos (T := S) (fun t ht => congrArg Reading.cell (tr t ht))⟩
  · rintro ⟨lo,m,_,rfl,rfl⟩ t ht
    exact (repeat_observe ((base S).mpr lo) t ht m).trans (by simp [translate,shift,scale,Claim.drift,Claim.word])

theorem rectangle (S : Nat) : Good c.word S c.lag c.drift ↔ c.atBox ≤ S := by
  by_cases early : S < c.obs
  · refine iff_of_false ?_ (by unfold Claim.atBox;omega)
    rintro ⟨_,r⟩
    exact Nat.not_le_of_lt early ((e.observations r.positive).mp r.readings).1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
  rw [e.tail,Claim.atBox,Nat.add_le_add_iff_left]

theorem any_rectangle (S : Nat) : (∃ q v, Good c.word S q v) ↔ c.atBox ≤ S := by
  rw [← e.rectangle]
  constructor
  · rintro ⟨q,v,W,r⟩
    obtain ⟨lo,m,hm,rfl,rfl⟩ := (e.observations r.positive).mp r.readings
    obtain ⟨U,u⟩ := Rectangle.hull_exists c.word S e.positive
    have tr : Translation.Events c.word c.drift c.lag S := fun t ht => e.events t (by omega)
    exact ⟨_,r.reduce_lag tr e.positive e.moves hm u⟩
  exact fun h => ⟨_,_,h⟩

end AtlasFrontier.Short62.Proved
