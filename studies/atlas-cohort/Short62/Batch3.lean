import Short62.Diagnostics
import Short62.LLRRRLRLLRRLLRR
import Short62.LRLRRLRRLLLR
import Short62.LLLLRLLRRLRLL
import Short62.LLRRRLRLRRLRLR
import Short62.LRLLRLRRLLRRR
import Short62.LLLLLRLLLLRLRLRR
import Short62.LRLRRLLLRLLLLRRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short62
open TurmiteLean LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRLLRRLLRR
def result : Record :=
  record (xs := path) proved .west seg740 seg741 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRRLLRR

namespace LRLRRLRRLLLR
def result : Record :=
  record (xs := path) proved .east seg1282 seg1283 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLRRLLLR

namespace LLLLRLLRRLRLL
def result : Record :=
  record (xs := path) proved .west seg1154 seg1155 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLRRLRLL

namespace LLRRRLRLRRLRLR
def result : Record :=
  record (xs := path) proved .south seg1383 seg1384 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLRRLRLR

namespace LRLLRLRRLLRRR
def result : Record :=
  record (xs := path) proved .north seg1385 seg1386 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLLRLRRLLRRR

namespace LLLLLRLLLLRLRLRR
def result : Record :=
  record (xs := path) proved .south seg957 seg958 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRLLLLRLRLRR

namespace LRLRRLLLRLLLLRRR
def result : Record :=
  record (xs := path) proved .south seg1405 seg1406 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLLLRLLLLRRR

def block3 : List Record := [
  LLRRRLRLLRRLLRR.result,
  LRLRRLRRLLLR.result,
  LLLLRLLRRLRLL.result,
  LLRRRLRLRRLRLR.result,
  LRLLRLRRLLRRR.result,
  LLLLLRLLLLRLRLRR.result,
  LRLRRLLLRLLLLRRR.result]

end AtlasFrontier.Short62
