import Short62.Diagnostics
import Short3000.LLRRRLRLRRLLLLLR
import Short3000.LRRLLRLRLLLLLLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short3000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRLRRLLLLLR
def result : Record :=
  Short350.Pieces.record evidence .east seg2794384 seg2794385 rfl
end LLRRRLRLRRLLLLLR

namespace LRRLLRLRLLLLLLRL
def result : Record :=
  Short350.Pieces.record evidence .north seg2849789 seg2849790 rfl
end LRRLLRLRLLLLLLRL

def block4 : List Record := [
  LLRRRLRLRRLLLLLR.result,
  LRRLLRLRLLLLLLRL.result]

end AtlasFrontier.Short3000
