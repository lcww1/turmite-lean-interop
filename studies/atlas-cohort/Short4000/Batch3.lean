import Short62.Diagnostics
import Short4000.LRRRRRLRRLLRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short4000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRRRRRLRRLLRLR
def result : Record :=
  Short350.Pieces.record evidence .east seg3633328 seg3633329 rfl
end LRRRRRLRRLLRLR

def block3 : List Record := [
  LRRRRRLRRLLRLR.result]

end AtlasFrontier.Short4000
