import Short62.Diagnostics
import Short2000.LLRLRRLRLLLLRLR
import Short2000.LLLRLRRLLRRLRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRRLRLLLLRLR
def result : Record :=
  Short350.Pieces.record evidence .south seg1927923 seg1927924 rfl
end LLRLRRLRLLLLRLR

namespace LLLRLRRLLRRLRRL
def result : Record :=
  Short350.Pieces.record evidence .south seg1978871 seg1978872 rfl
end LLLRLRRLLRRLRRL

def block7 : List Record := [
  LLRLRRLRLLLLRLR.result,
  LLLRLRRLLRRLRRL.result]

end AtlasFrontier.Short2000
