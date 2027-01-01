import Short62.Diagnostics
import Short3000.LRLRRLRRRLRRL
import Short3000.LLRRLRLLLLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short3000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRRLRRRLRRL
def result : Record :=
  Short350.Pieces.record evidence .south seg2697261 seg2697262 rfl
end LRLRRLRRRLRRL

namespace LLRRLRLLLLRR
def result : Record :=
  Short350.Pieces.record evidence .north seg2744473 seg2744474 rfl
end LLRRLRLLLLRR

def block3 : List Record := [
  LRLRRLRRRLRRL.result,
  LLRRLRLLLLRR.result]

end AtlasFrontier.Short3000
