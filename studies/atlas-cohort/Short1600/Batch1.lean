import Short62.Diagnostics
import Short1600.LLRLRLRRLLLRRL
import Short1600.LLLLRLRRLLL
import Short1600.LRRLRLLRRLRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1600
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLRRLLLRRL
def result : Record :=
  record (xs := path) proved .north seg1300311 seg1300312 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLRRLLLRRL

namespace LLLLRLRRLLL
def result : Record :=
  record (xs := path) proved .west seg1301660 seg1301661 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLRRLLL

namespace LRRLRLLRRLRLR
def result : Record :=
  record (xs := path) proved .north seg1329111 seg1329112 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRLRLLRRLRLR

def block1 : List Record := [
  LLRLRLRRLLLRRL.result,
  LLLLRLRRLLL.result,
  LRRLRLLRRLRLR.result]

end AtlasFrontier.Short1600
