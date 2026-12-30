import Short62.Diagnostics
import Short62.LLLLRLRRLLR
import Short62.LLLRLLRRLLRLRLR
import Short62.LLRLRLLLRLLRR
import Short62.LLRRLLRLLLRRL
import Short62.LLLLRLLRRLLRR
import Short62.LLLLRRRRLRL
import Short62.LLLRRRLLRLLRLLLR
import Short62.LLLLLLRLRRL
import Short62.LLLLRRLRRRL
import Short62.LLRRRLRLRLRRLRRL
import Short62.LLLLRRRLLLRRRRRR
import Short62.LRLRRRRLLLRRRLL
import Short62.LLRLLLLLLLRRRLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short62
open TurmiteLean LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLRLRRLLR
def result : Record :=
  record (xs := path) proved .west seg308 seg309 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLRRLLR

namespace LLLRLLRRLLRLRLR
def result : Record :=
  record (xs := path) proved .south seg481 seg482 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRRLLRLRLR

namespace LLRLRLLLRLLRR
def result : Record :=
  record (xs := path) proved .east seg456 seg457 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLLRLLRR

namespace LLRRLLRLLLRRL
def result : Record :=
  record (xs := path) proved .north seg473 seg474 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLLRLLLRRL

namespace LLLLRLLRRLLRR
def result : Record :=
  record (xs := path) proved .west seg502 seg503 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLRRLLRR

namespace LLLLRRRRLRL
def result : Record :=
  record (xs := path) proved .west seg534 seg535 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRRRRLRL

namespace LLLRRRLLRLLRLLLR
def result : Record :=
  record (xs := path) proved .south seg433 seg434 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLLRLLRLLLR

namespace LLLLLLRLRRL
def result : Record :=
  record (xs := path) proved .north seg689 seg690 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLRLRRL

namespace LLLLRRLRRRL
def result : Record :=
  record (xs := path) proved .east seg758 seg759 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRRLRRRL

namespace LLRRRLRLRLRRLRRL
def result : Record :=
  record (xs := path) proved .north seg387 seg388 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLRLRRLRRL

namespace LLLLRRRLLLRRRRRR
def result : Record :=
  record (xs := path) proved .east seg452 seg453 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRRRLLLRRRRRR

namespace LRLRRRRLLLRRRLL
def result : Record :=
  record (xs := path) proved .south seg779 seg780 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRLLLRRRLL

namespace LLRLLLLLLLRRRLLL
def result : Record :=
  record (xs := path) proved .west seg734 seg735 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLLLLLLLRRRLLL

def block1 : List Record := [
  LLLLRLRRLLR.result,
  LLLRLLRRLLRLRLR.result,
  LLRLRLLLRLLRR.result,
  LLRRLLRLLLRRL.result,
  LLLLRLLRRLLRR.result,
  LLLLRRRRLRL.result,
  LLLRRRLLRLLRLLLR.result,
  LLLLLLRLRRL.result,
  LLLLRRLRRRL.result,
  LLRRRLRLRLRRLRRL.result,
  LLLLRRRLLLRRRRRR.result,
  LRLRRRRLLLRRRLL.result,
  LLRLLLLLLLRRRLLL.result]

end AtlasFrontier.Short62
