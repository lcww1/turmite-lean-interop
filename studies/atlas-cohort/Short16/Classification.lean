import Short16.LLRRRLRLRRLLLR
import Short62.Spectrum

/-! The path with one base-period gap. This part uses only the blank
trajectory, its translating readings and the minimum visit witness.
No permanence assumption enters the reduction to the least lag. -/
namespace AtlasFrontier.Short16.LLRRRLRLRRLLLR
open TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.Itinerary LastFailure Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
attribute [local irreducible] orbit

theorem positive : 0 < 726 := by decide
theorem moves : band.drift ≠ (0,0) := by decide
theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel
theorem alternative : LeastAlternative claim := alt_sound (by decide +kernel)

theorem classified : Classified band TurmiteInterop.blank 101300 726 1 true :=
  classify observations positive moves walk (by decide +kernel)
    (Grouped.sound (key := (1,33)) (by decide +kernel))
    ((rotationTest_iff (ant band) 1).mpr ⟨1,alternative.1,alternative.2.1,alternative.2.2.1⟩)

theorem clocks (S : Nat) :
    ((∃ q v, 0 < q ∧ Translation.Positions band.word v q S) ↔ 101298 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Poses band.word v q S) ↔ 101299 ≤ S) ∧
    ((∃ q, 0 < q ∧ ∀ t, S ≤ t → relativeTurn band.word (t+q) = relativeTurn band.word t) ↔
      101299 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Events band.word v q S) ↔ 101300 ≤ S) := by
  obtain ⟨p,b,e⟩ := boundary.onsets observations
  have pose := any_pose_iff positive b S
  refine ⟨any_position_iff positive p S,pose,?_,any_event_iff positive e S⟩
  have base := (p _).mpr (Nat.le_refl _)
  rw [← pose]
  constructor
  · rintro ⟨q,hq,t⟩
    obtain ⟨v,tr⟩ := (TurnGeometry.turns_iff_pose (T := S) (q := q) moves base).mp t
    exact ⟨q,v,hq,tr⟩
  · rintro ⟨q,v,hq,h⟩
    exact ⟨q,hq,(TurnGeometry.turns_iff_pose (T := S) (q := q) moves base).mpr ⟨v,h⟩⟩

theorem lower (S : Nat) : (∃ q v, Good band.word S q v) → 101300 ≤ S := by
  rintro ⟨q,v,W,r⟩
  exact (clocks S).2.2.2.mp ⟨q,v,r.positive,r.readings⟩

theorem any_rectangle (S : Nat) :
    (∃ q v, Good band.word S q v) ↔ Good band.word S 726 band.drift := by
  constructor
  · intro h
    have lo := lower S h
    obtain ⟨q,v,W,r⟩ := h
    obtain ⟨m,hm,rfl,rfl⟩ := classified.allowed r.positive
      (T := S) (v := v) (fun t ht => congrArg Reading.cell (r.readings t ht))
    obtain ⟨U,u⟩ := Rectangle.hull_exists band.word S positive
    have tr : Translation.Events band.word band.drift 726 S := fun t ht => observations t (by omega)
    exact ⟨_,r.reduce_lag tr positive moves hm u⟩
  exact fun h => ⟨_,_,h⟩

end AtlasFrontier.Short16.LLRRRLRLRRLLLR
