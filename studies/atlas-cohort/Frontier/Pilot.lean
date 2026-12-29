import TurmiteInterop.GroupedVisits
import Frontier.Entrance
import Frontier.Classification
import Frontier.Atlas.LLRRLLRLLLLR
import Frontier.Atlas.LLLRLLRRRLRR
import Cohort.Primitive

/-! Two twelve-letter cases. Only the prepared starts are unconditional.
The blank theorems expose the original orbit entrance as a premise. -/
namespace AtlasFrontier
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

namespace LLRRLLRLLLLR
open TurmiteLean.Highways.Frontier.LLRRLLRLLLLR

theorem literal : AtlasCohort.primitive band.word.turns = true ∧
    period = 66 ∧ band.drift = (-1,-1) := by decide +kernel

theorem evidence : Evidence band a0 a66 66 1 true :=
  ⟨continuation,by decide +kernel,by decide +kernel,
    Grouped.sound (key := (0,517)) (by decide +kernel),by decide +kernel⟩

theorem panel : Classified band (PowerTransfer.state (band.expand a0)) 0 66 1 true :=
  evidence.prepared

theorem from_blank (hit : band.Entry a0 (TurmiteLean.Highways.orbit band.word clock)) :
    Classified band blank clock 66 1 true := evidence.blank hit

def window : Window := ⟨⟨-484,-493,942,940⟩,9⟩

theorem cutoff : window.finished band = true ∧
    (window.targets band).length = 228 := by decide +kernel

theorem finite_entrance (bounds : window.bounded band clock)
    (report : window.compare band a0 clock) :
    Classified band blank clock 66 1 true :=
  from_blank ((Window.entry_iff cutoff.1 bounds).mpr report)

end LLRRLLRLLLLR

namespace LLLRLLRRRLRR
open TurmiteLean.Highways.Frontier.LLLRLLRRRLRR

theorem literal : AtlasCohort.primitive band.word.turns = true ∧
    period = 196 ∧ band.drift = (-2,2) := by decide +kernel

theorem evidence : Evidence band a0 a196 196 3 false :=
  ⟨continuation,by decide +kernel,by decide +kernel,
    Grouped.sound (key := (0,96)) (by decide +kernel),by decide +kernel⟩

theorem panel : Classified band (PowerTransfer.state (band.expand a0)) 0 196 3 false :=
  evidence.prepared

theorem from_blank (hit : band.Entry a0 (TurmiteLean.Highways.orbit band.word clock)) :
    Classified band blank clock 196 3 false := evidence.blank hit

def window : Window := ⟨⟨-404,-403,834,821⟩,31⟩

theorem cutoff : window.finished band = true ∧
    (window.targets band).length = 1533 := by decide +kernel

theorem finite_entrance (bounds : window.bounded band clock)
    (report : window.compare band a0 clock) :
    Classified band blank clock 196 3 false :=
  from_blank ((Window.entry_iff cutoff.1 bounds).mpr report)

end LLLRLLRRRLRR

end AtlasFrontier
