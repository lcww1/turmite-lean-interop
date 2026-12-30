import Short62.Diagnostics
import Short30.LLRRRLRRRLRLLLL
import Short30.LLLLLLLLRRRRLRLL
import Short30.LLLLLRLLLRLRLLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short30
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRRRLRLLLL
def result : Record :=
  record (xs := path) proved .north seg72871 seg72872 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRRRLRLLLL

namespace LLLLLLLLRRRRLRLL
def result : Record :=
  record (xs := path) proved .north seg82639 seg82640 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLLLRRRRLRLL

namespace LLLLLRLLLRLRLLR
def result : Record :=
  record (xs := path) proved .east seg86450 seg86451 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRLLLRLRLLR

def block7 : List Record := [
  LLRRRLRRRLRLLLL.result,
  LLLLLLLLRRRRLRLL.result,
  LLLLLRLLLRLRLLR.result]

end AtlasFrontier.Short30
