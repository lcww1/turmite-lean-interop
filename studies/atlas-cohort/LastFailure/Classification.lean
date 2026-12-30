import LastFailure.Blank
import LastFailure.Visit

namespace AtlasFrontier.LastFailure
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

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
