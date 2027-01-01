import Short62.Diagnostics
import Short1600.LLLRLLRRLRLLLLLL
import Short1600.LLRRRLRRRRRLR
import Short1600.LLRRRLLLRLLLLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1600
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLLRRLRLLLLLL
def result : Record :=
  Short350.Pieces.record evidence .east seg1487954 seg1487955 rfl
end LLLRLLRRLRLLLLLL

namespace LLRRRLRRRRRLR
def result : Record :=
  record (xs := path) proved .north seg1493669 seg1493670 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRRRRRLR

namespace LLRRRLLLRLLLLRR
def result : Record :=
  record (xs := path) proved .west seg1503644 seg1503645 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLLRLLLLRR

def block6 : List Record := [
  LLLRLLRRLRLLLLLL.result,
  LLRRRLRRRRRLR.result,
  LLRRRLLLRLLLLRR.result]

end AtlasFrontier.Short1600
