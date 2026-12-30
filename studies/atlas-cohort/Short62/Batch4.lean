import Short62.Diagnostics
import Short62.LLLRRRLLRRRLLLRL
import Short62.LRLRRRRLLRLRRRL
import Short62.LRLRRRLLLRRLRR
import Short62.LRLRLRLRLLRL
import Short62.LRRRLLRLRLLLRRRR
import Short62.LLLLRLLLRRLRLRLR
import Short62.LLRRRLRLLRRLRRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short62
open TurmiteLean LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRRRLLRRRLLLRL
def result : Record :=
  record (xs := path) proved .west seg1348 seg1349 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLLRRRLLLRL

namespace LRLRRRRLLRLRRRL
def result : Record :=
  record (xs := path) proved .north seg1395 seg1396 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRLLRLRRRL

namespace LRLRRRLLLRRLRR
def result : Record :=
  record (xs := path) proved .north seg1465 seg1466 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRLLLRRLRR

namespace LRLRLRLRLLRL
def result : Record :=
  record (xs := path) proved .east seg1584 seg1585 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLRLLRL

namespace LRRRLLRLRLLLRRRR
def result : Record :=
  record (xs := path) proved .west seg1654 seg1655 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRRLLRLRLLLRRRR

namespace LLLLRLLLRRLRLRLR
def result : Record :=
  record (xs := path) proved .east seg930 seg931 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLLRRLRLRLR

namespace LLRRRLRLLRRLRRLR
def result : Record :=
  record (xs := path) proved .north seg1209 seg1210 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRRLRRLR

def block4 : List Record := [
  LLLRRRLLRRRLLLRL.result,
  LRLRRRRLLRLRRRL.result,
  LRLRRRLLLRRLRR.result,
  LRLRLRLRLLRL.result,
  LRRRLLRLRLLLRRRR.result,
  LLLLRLLLRRLRLRLR.result,
  LLRRRLRLLRRLRRLR.result]

end AtlasFrontier.Short62
