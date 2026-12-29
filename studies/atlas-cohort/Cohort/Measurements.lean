import Cohort.History.Atlas
import TurmiteInterop.VisitCount

/-! Kernel input for a family. The witness names a cell, not a claimed count
of its visits. Every check uses the actual packed blank history. -/
namespace AtlasCohort
open TurmiteLean.Highways TurmiteInterop.Itinerary
set_option autoImplicit false

def measured (e : Atlas.Entry) (m : Nat) (z : TurmiteLean.Cell) : Bool :=
  PackedReplay.safe e.toPattern &&
    checkAt ((PackedReplay.departures e.toPattern).map (driftKey e.drift)) m (driftKey e.drift z)

structure Family where
  entry : Atlas.Entry
  minimum : Nat
  witness : TurmiteLean.Cell
  checked : measured entry minimum witness = true

end AtlasCohort
