import Short62.Diagnostics
import Short2500.LLLRLLRLLRLLLLL
import Short2500.LRLLRLRLLRRLLRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2500
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLLRLLRLLLLL
def result : Record :=
  Short350.Pieces.record evidence .east seg2186824 seg2186825 rfl
end LLLRLLRLLRLLLLL

namespace LRLLRLRLLRRLLRLR
def result : Record :=
  Short350.Pieces.record evidence .north seg2194665 seg2194666 rfl
end LRLLRLRLLRRLLRLR

def block3 : List Record := [
  LLLRLLRLLRLLLLL.result,
  LRLLRLRLLRRLLRLR.result]

end AtlasFrontier.Short2500
