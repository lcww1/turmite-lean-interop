import Short62.Diagnostics
import Short1600.LLRLRLRRLLLLLRLL
import Short1600.LRLRLRRLRRRRL
import Short1600.LRRLLLRLLLRLLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1600
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLRRLLLLLRLL
def result : Record :=
  record (xs := path) proved .east seg1462770 seg1462771 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLRRLLLLLRLL

namespace LRLRLRRLRRRRL
def result : Record :=
  record (xs := path) proved .north seg1470639 seg1470640 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLRRRRL

namespace LRRLLLRLLLRLLRL
def result : Record :=
  record (xs := path) proved .west seg1477028 seg1477029 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRLLLRLLLRLLRL

def block5 : List Record := [
  LLRLRLRRLLLLLRLL.result,
  LRLRLRRLRRRRL.result,
  LRRLLLRLLLRLLRL.result]

end AtlasFrontier.Short1600
