import Short62.Diagnostics
import Short38.LRRLRLRRRLLLL
import Short38.LRLLRLRLRLLLRRRR
import Short38.LLLRRRL
import Short38.LLRRRLRLLLRLLRLR
import Short38.LLRRRLRLLRRLRRR
import Short38.LLRRRLRLLRRLLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short38
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRRLRLRRRLLLL
def result : Record :=
  record (xs := path) proved .east seg5544 seg5545 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRLRLRRRLLLL

namespace LRLLRLRLRLLLRRRR
def result : Record :=
  record (xs := path) proved .east seg4930 seg4931 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLLRLRLRLLLRRRR

namespace LLLRRRL
def result : Record :=
  record (xs := path) proved .north seg5715 seg5716 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRL

namespace LLRRRLRLLLRLLRLR
def result : Record :=
  record (xs := path) proved .east seg5878 seg5879 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLLRLLRLR

namespace LLRRRLRLLRRLRRR
def result : Record :=
  record (xs := path) proved .north seg5965 seg5966 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRRLRRR

namespace LLRRRLRLLRRLLR
def result : Record :=
  record (xs := path) proved .south seg6603 seg6604 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRRLLR

def block2 : List Record := [
  LRRLRLRRRLLLL.result,
  LRLLRLRLRLLLRRRR.result,
  LLLRRRL.result,
  LLRRRLRLLLRLLRLR.result,
  LLRRRLRLLRRLRRR.result,
  LLRRRLRLLRRLLR.result]

end AtlasFrontier.Short38
