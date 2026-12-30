import Short62.Diagnostics
import Short38.LLLLLLRRRLRRL
import Short38.LLRLRLLRLLLLL
import Short38.LLLLLRRLLLLRLRRL
import Short38.LLLRLRLLLLRRR
import Short38.LLLRRRLLLLRRLLRL
import Short38.LLRLRRLLRLRLRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short38
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLLLRRRLRRL
def result : Record :=
  record (xs := path) proved .east seg5476 seg5477 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLRRRLRRL

namespace LLRLRLLRLLLLL
def result : Record :=
  record (xs := path) proved .east seg7024 seg7025 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLRLLLLL

namespace LLLLLRRLLLLRLRRL
def result : Record :=
  record (xs := path) proved .north seg5817 seg5818 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRRLLLLRLRRL

namespace LLLRLRLLLLRRR
def result : Record :=
  record (xs := path) proved .north seg7575 seg7576 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLRLLLLRRR

namespace LLLRRRLLLLRRLLRL
def result : Record :=
  record (xs := path) proved .north seg7701 seg7702 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLLLLRRLLRL

namespace LLRLRRLLRLRLRRL
def result : Record :=
  record (xs := path) proved .west seg8276 seg8277 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLRLRLRRL

def block3 : List Record := [
  LLLLLLRRRLRRL.result,
  LLRLRLLRLLLLL.result,
  LLLLLRRLLLLRLRRL.result,
  LLLRLRLLLLRRR.result,
  LLLRRRLLLLRRLLRL.result,
  LLRLRRLLRLRLRRL.result]

end AtlasFrontier.Short38
