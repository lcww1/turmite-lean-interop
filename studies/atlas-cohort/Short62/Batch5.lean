import Short62.Diagnostics
import Short62.LLRRRLLLLRRR
import Short62.LLLLLLLLRLLLRLLR
import Short62.LLRRRLRLLRRLRR
import Short62.LLRRRLRLRLRLLL
import Short62.LLLLLRLLLRRLLRRL
import Short62.LRLRLRRLLLRRLL
import Short62.LLRRRLRLLRLLRRRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short62
open TurmiteLean LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLLLLRRR
def result : Record :=
  record (xs := path) proved .east seg1672 seg1673 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLLLRRR

namespace LLLLLLLLRLLLRLLR
def result : Record :=
  record (xs := path) proved .north seg1643 seg1644 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLLLRLLLRLLR

namespace LLRRRLRLLRRLRR
def result : Record :=
  record (xs := path) proved .west seg1754 seg1755 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRRLRR

namespace LLRRRLRLRLRLLL
def result : Record :=
  record (xs := path) proved .east seg1556 seg1557 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLRLRLLL

namespace LLLLLRLLLRRLLRRL
def result : Record :=
  record (xs := path) proved .east seg2074 seg2075 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRLLLRRLLRRL

namespace LRLRLRRLLLRRLL
def result : Record :=
  record (xs := path) proved .north seg1927 seg1928 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLLLRRLL

namespace LLRRRLRLLRLLRRRR
def result : Record :=
  record (xs := path) proved .south seg2075 seg2076 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRLLRRRR

def block5 : List Record := [
  LLRRRLLLLRRR.result,
  LLLLLLLLRLLLRLLR.result,
  LLRRRLRLLRRLRR.result,
  LLRRRLRLRLRLLL.result,
  LLLLLRLLLRRLLRRL.result,
  LRLRLRRLLLRRLL.result,
  LLRRRLRLLRLLRRRR.result]

end AtlasFrontier.Short62
