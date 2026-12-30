import LastFailure.Inventory
import FinalR.Clock
import TurmiteInterop.GroupedVisits
import Cohort.Primitive

/-! Recover the visit-count classification directly from verified departure
rays. A packed entrance or rectangle at the observation onset is unnecessary. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

theorem classify {b : Zone} {T p m : Nat} {xs : List Cell}
    (ev : Translation.Events b.word b.drift p T)
    (hp : 0 < p) (hd : b.drift ≠ (0,0)) (walk : Path b.word T p xs)
    (test : checkLeast xs b.drift p = true)
    (count : checkMinimum (xs.reverse.map (driftKey b.drift)) m = true)
    (rot : rotationTest (ant b) m = true) : Classified b blank T p m true := by
  have leg : b.Tail p (TurmiteLean.Highways.orbit b.word T) := by
    refine ⟨hp,hd,?_⟩
    intro k j _
    rw [run_orbit,run_orbit,Nat.add_comm (p*k),← Nat.add_assoc]
    exact repeat_observe ev _ (by omega) k
  have link (i : Nat) : runFrom b.word TurmiteLean.Highways.blank i =
      TurmiteLean.Highways.orbit b.word i := by
    have e := run_orbit b.word 0 i
    rw [Nat.zero_add] at e
    exact e
  rw [← link] at leg
  have tr : Translates (ant b) blank T p b.drift := AtlasFrontier.translation leg
  have eq : xs = (List.range p).map fun i => pos (ant b) blank (T+i) := by
    apply List.ext_getElem
    · simp [walk.1]
    intro i h _
    rw [List.getElem_map,List.getElem_range,walk.2]
    exact (congrArg TurmiteLean.Highways.State.cell (link _)).symm.trans
      (physical b.word TurmiteLean.Highways.blank _).symm
  have least := checkLeast_sound (valid_blank _) hp hd tr (by rw [← eq]; exact test)
  let h : Plan (ant b) blank := ⟨T,p,b.drift,valid_blank _,hp,hd,tr,least.2⟩
  have ok : checkMinimum h.keys m = true := by rw [eq] at count; exact count
  refine ⟨tr,least,⟨h,rfl,rfl,rfl,fun _ c => h.minimum_of_check c ok⟩,?_⟩
  obtain ⟨_,clear⟩ := h.clear_exists
  have f := (h.rotation_iff (fun _ _ _ => rfl) (h.minimum_of_check clear ok)).mpr rot
  have len := PowerTransfer.alphabet b.word
  exact ⟨h.all_multiples len clear f,h.aperiodic len clear f⟩

end AtlasFrontier.LastFailure
