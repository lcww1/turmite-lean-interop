import Ten.Period172Data
import GapBlank.Boundary

/-! Use the vertical coordinate as X and horizontal as Y. Both advance
by two per period. The cutoff y − x > −188 keeps every relevant
exterior mark and excludes every future read. -/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit
open TurmiteInterop.Replay


def axis : Diagonal := ⟨true,true,2,-97,101,-188,true,0,0⟩

def marks : List Cell := [
  (103,-82),(106,-81),(108,-79),(113,-54),(114,-51),
  (129,-50),(132,-49),(133,-38),(134,-9),(136,-7)]

def quadrant : Panel := ⟨101,-97,36,273⟩

theorem checked : axis.inspect grid at9620165 broad quadrant marks = true := by
  decide +kernel

end AtlasFrontier.Ten
