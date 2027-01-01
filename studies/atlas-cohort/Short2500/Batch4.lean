import Short62.Diagnostics
import Short2500.LLLRLRRLRLRRLRRR
import Short2500.LRRRRLRRRLLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2500
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLRRLRLRRLRRR
def result : Record :=
  Short350.Pieces.record evidence .west seg2258436 seg2258437 rfl
end LLLRLRRLRLRRLRRR

namespace LRRRRLRRRLLRR
def result : Record :=
  Short350.Pieces.record evidence .south seg2283783 seg2283784 rfl
end LRRRRLRRRLLRR

def block4 : List Record := [
  LLLRLRRLRLRRLRRR.result,
  LRRRRLRRRLLRR.result]

end AtlasFrontier.Short2500
