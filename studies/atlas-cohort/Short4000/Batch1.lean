import Short62.Diagnostics
import Short4000.LRLLRLRLRLLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short4000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLLRLRLRLLLL
def result : Record :=
  Short350.Pieces.record evidence .east seg3523216 seg3523217 rfl
end LRLLRLRLRLLLL

def block1 : List Record := [
  LRLLRLRLRLLLL.result]

end AtlasFrontier.Short4000
