import Short62.Diagnostics
import Short3000.LLRLRLLLLRLRRR
import Short3000.LLRRRRLRLLLRRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short3000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLLLLRLRRR
def result : Record :=
  Short350.Pieces.record evidence .south seg2909441 seg2909442 rfl
end LLRLRLLLLRLRRR

namespace LLRRRRLRLLLRRLRR
def result : Record :=
  Short350.Pieces.record evidence .south seg2945537 seg2945538 rfl
end LLRRRRLRLLLRRLRR

def block6 : List Record := [
  LLRLRLLLLRLRRR.result,
  LLRRRRLRLLLRRLRR.result]

end AtlasFrontier.Short3000
