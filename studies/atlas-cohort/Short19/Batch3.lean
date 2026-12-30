import Short62.Diagnostics
import Short19.LLRRRLRLLLLRLLLL
import Short19.LLRRRLRLLLRLLRRL
import Short19.LLLLLLRRLLRRLRL
import Short19.LLRRRLRLRLLRLRRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short19
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRLLLLRLLLL
def result : Record :=
  record (xs := path) proved .south seg192689 seg192690 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLLLRLLLL

namespace LLRRRLRLLLRLLRRL
def result : Record :=
  record (xs := path) proved .north seg193421 seg193422 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLLRLLRRL

namespace LLLLLLRRLLRRLRL
def result : Record :=
  record (xs := path) proved .west seg194332 seg194333 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLRRLLRRLRL

namespace LLRRRLRLRLLRLRRR
def result : Record :=
  record (xs := path) proved .south seg196107 seg196108 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLRLLRLRRR

def block3 : List Record := [
  LLRRRLRLLLLRLLLL.result,
  LLRRRLRLLLRLLRRL.result,
  LLLLLLRRLLRRLRL.result,
  LLRRRLRLRLLRLRRR.result]

end AtlasFrontier.Short19
