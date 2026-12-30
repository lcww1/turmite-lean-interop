import LastFailure.Blank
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

namespace LLRL
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
attribute [local irreducible] TurmiteLean.Highways.orbit

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

theorem alternative : Agrees (ant band) 1 1 := by
  intro i hi
  rw [show i = 0 by omega]
  rfl

theorem classified : Classified band blank 256241 384 1 true :=
  classify translation (by decide) (by decide) walk (by decide +kernel)
    (Grouped.sound (key := (0,91)) (by decide +kernel)) (by decide +kernel)

theorem clock : Translation.Join band.word (4,4) 384 256240 := by
  refine ⟨by decide,by decide,fun h => classified.allowed h,?_,?_,?_,translation⟩
  · change (track 256623).cell ≠ shift (4,4) 1 (track 256239).cell
    rw [(Comparison.state_at seg256623).1,(Comparison.state_at seg256239).1]
    decide +kernel
  · change (track 256624).cell = shift (4,4) 1 (track 256240).cell
    rw [(Comparison.state_at seg256624).1,(Comparison.state_at seg256240).1]
    decide +kernel
  · intro eq
    have h := congrArg PowerTransfer.side eq
    change PowerTransfer.side (track 256624).heading = PowerTransfer.side (track 256240).heading at h
    rw [(Comparison.state_at seg256624).2.1,(Comparison.state_at seg256240).2.1] at h
    exact (by decide +kernel : at256624.heading ≠ at256240.heading) h

/-- Even allowing an arbitrary lag, drift and axis-aligned panel does
not fill either gap. -/
theorem any_lag (S : Nat) :
    (∃ p d, Good band.word S p d) ↔
      (256284 ≤ S ∧ S ≤ 256317) ∨ (256470 ≤ S ∧ S ≤ 256701) ∨ 256854 ≤ S := by
  rw [← starts]
  constructor
  · rintro ⟨q,v,W,r⟩
    obtain ⟨lo,m,hm,rfl,rfl⟩ := (clock.event_lags r.positive).mp r.readings
    obtain ⟨U,u⟩ := Rectangle.hull_exists band.word S clock.positive
    exact ⟨_,r.reduce_lag ((clock.events_iff S).mpr lo) clock.positive clock.moves hm u⟩
  exact fun h => ⟨_,_,h⟩

end LLRL
end AtlasFrontier.LastFailure
