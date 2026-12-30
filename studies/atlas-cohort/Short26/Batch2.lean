import Short62.Diagnostics
import Short26.LLRLRRLLLRRRR
import Short26.LLLRLRRLRLLRLLLL
import Short26.LLRLRLLRRLLLLLR
import Short26.LLRLRLLRRLLLLLL
import Short26.LLRRLRLRRLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short26
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRRLLLRRRR
def result : Record :=
  record (xs := path) proved .west seg16808 seg16809 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLRRRR

namespace LLLRLRRLRLLRLLLL
def result : Record :=
  record (xs := path) proved .north seg16153 seg16154 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLRRLRLLRLLLL

namespace LLRLRLLRRLLLLLR
def result : Record :=
  record (xs := path) proved .south seg17489 seg17490 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLRRLLLLLR

namespace LLRLRLLRRLLLLLL
def result : Record :=
  record (xs := path) proved .north seg17641 seg17642 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLRRLLLLLL

namespace LLRRLRLRRLRL
def result : Record :=
  record (xs := path) proved .east seg18272 seg18273 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLRLRRLRL

def block2 : List Record := [
  LLRLRRLLLRRRR.result,
  LLLRLRRLRLLRLLLL.result,
  LLRLRLLRRLLLLLR.result,
  LLRLRLLRRLLLLLL.result,
  LLRRLRLRRLRL.result]

end AtlasFrontier.Short26
