import Short62.Diagnostics
import Short1600.LLRLRLLLLRLRLRRL
import Short1600.LLRRRLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1600
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLLLLRLRLRRL
def result : Record :=
  Short350.Pieces.record evidence .west seg1506326 seg1506327 rfl
end LLRLRLLLLRLRLRRL

namespace LLRRRLLL
def result : Record :=
  record (xs := path) proved .east seg1543280 seg1543281 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLL

def block7 : List Record := [
  LLRLRLLLLRLRLRRL.result,
  LLRRRLLL.result]

end AtlasFrontier.Short1600
