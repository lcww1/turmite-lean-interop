import Short62.Diagnostics
import Short4000.LLRRRLRLRLLRLRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short4000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRLRLLRLRLL
def result : Record :=
  Short350.Pieces.record evidence .south seg3595333 seg3595334 rfl
end LLRRRLRLRLLRLRLL

def block2 : List Record := [
  LLRRRLRLRLLRLRLL.result]

end AtlasFrontier.Short4000
