import Short62.Diagnostics
import Short4000.LLRRLLRRRLRLL
import Short4000.LLRLRLRRRLLRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short4000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRLLRRRLRLL
def result : Record :=
  Short350.Pieces.record evidence .south seg3778751 seg3778752 rfl
end LLRRLLRRRLRLL

namespace LLRLRLRRRLLRLR
def result : Record :=
  Short350.Pieces.record evidence .east seg3793406 seg3793407 rfl
end LLRLRLRRRLLRLR

def block4 : List Record := [
  LLRRLLRRRLRLL.result,
  LLRLRLRRRLLRLR.result]

end AtlasFrontier.Short4000
