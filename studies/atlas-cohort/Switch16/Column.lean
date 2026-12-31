import TurmiteInterop.ExtremeVisits
import SwitchGuard

/-! Resolve the western history using any one of 848 tests. The input
digits alone do not assume that the sites were never visited. -/
namespace AtlasFrontier.SwitchGuard.Landing
open TurmiteInterop TurmiteInterop.Itinerary
open LastFailure.Switch.Approach (sector)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem first_three : Corner.FirstChange word 3 := by
  refine ⟨by decide,?_,by decide⟩
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl|rfl|rfl <;> decide

variable {t : Nat} (late : Strict) (ready : Ready t)
include late ready

theorem adjacent (y : Int) (lo : -545 ≤ y) (hi : y ≤ 302) :
    Corner.Reached word t (542,y) ↔ Corner.Reached word t west := by
  apply first_three.column true 542 (-545) 302 _ lo hi (by decide) (by decide)
  intro u l h
  obtain ⟨inMask,phase⟩ := column u l h
  refine ⟨?_,(ready.2.field _ inMask).symm.trans phase,?_⟩
  · have pose : (walk word blank t).cell = (-44,-510) := ready.2.cell.symm
    unfold pos
    rw [pose]
    simp
  · rintro ⟨i,hi,eq⟩
    apply earlier late ready i (by omega)
    unfold X
    rw [eq]
    exact ⟨by change (543 : Int) ≤ 543; decide,h⟩

/-- From the verified cut onwards the conclusion uses no information
about the missing earlier part of the western column. -/
theorem from_cut (i : Nat) (lo : t ≤ i) :
    X i = west ↔ i = t+769664+8 ∨ i = t+769664+12 := by
  by_cases lt : i < t+769664
  · exact iff_of_false (away late ready i lo lt).2 (by omega)
  by_cases hi : i < t+769664+72
  · have h := (approach late ready (i-(t+769664)) (by omega)).1
    rw [show t+769664+(i-(t+769664)) = i by omega] at h
    rw [h]; omega
  exact iff_of_false (frozen late ready (by decide) i (by omega)) (by omega)

theorem west_iff (y : Int) (lo : -545 ≤ y) (hi : y ≤ 302) :
    (∀ i, X i = west ↔ i = t+769664+8 ∨ i = t+769664+12) ↔
    ¬ Corner.Reached word t (542,y) := by
  rw [adjacent late ready y lo hi]
  constructor
  · rintro only ⟨i,le,hit⟩
    have := (only i).mp hit
    omega
  · intro no i
    by_cases before : i < t
    · exact iff_of_false (fun h => no ⟨i,Nat.le_of_lt before,h⟩) (by omega)
    exact from_cut late ready i (by omega)

end AtlasFrontier.SwitchGuard.Landing
