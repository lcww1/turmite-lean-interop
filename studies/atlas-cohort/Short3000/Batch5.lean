import Short62.Diagnostics
import Short3000.LLRLRRLRLLLRR
import Short3000.LLRRLLRLLLRRRRRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short3000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRRLRLLLRR
def result : Record :=
  Short350.Pieces.record evidence .east seg2855904 seg2855905 rfl
end LLRLRRLRLLLRR

namespace LLRRLLRLLLRRRRRR
def result : Record :=
  Short350.Pieces.record evidence .south seg2888787 seg2888788 rfl
end LLRRLLRLLLRRRRRR

def block5 : List Record := [
  LLRLRRLRLLLRR.result,
  LLRRLLRLLLRRRRRR.result]

end AtlasFrontier.Short3000
