import Short62.Diagnostics
import Short38.LLRLRLLRRLLLLL
import Short38.LLRRLRLRRLL
import Short38.LLLRRRRRLLRLLRR
import Short38.LLLLLLLRRLLRLRR
import Short38.LLRLRRLLLRRLL
import Short38.LRRLLRLRRLLRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short38
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLLRRLLLLL
def result : Record :=
  record (xs := path) proved .west seg11932 seg11933 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLRRLLLLL

namespace LLRRLRLRRLL
def result : Record :=
  record (xs := path) proved .east seg12246 seg12247 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLRLRRLL

namespace LLLRRRRRLLRLLRR
def result : Record :=
  record (xs := path) proved .north seg10967 seg10968 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRRRLLRLLRR

namespace LLLLLLLRRLLRLRR
def result : Record :=
  record (xs := path) proved .west seg11004 seg11005 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLLRRLLRLRR

namespace LLRLRRLLLRRLL
def result : Record :=
  record (xs := path) proved .east seg13426 seg13427 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLRRLL

namespace LRRLLRLRRLLRLR
def result : Record :=
  record (xs := path) proved .south seg13519 seg13520 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRLLRLRRLLRLR

def block6 : List Record := [
  LLRLRLLRRLLLLL.result,
  LLRRLRLRRLL.result,
  LLLRRRRRLLRLLRR.result,
  LLLLLLLRRLLRLRR.result,
  LLRLRRLLLRRLL.result,
  LRRLLRLRRLLRLR.result]

end AtlasFrontier.Short38
