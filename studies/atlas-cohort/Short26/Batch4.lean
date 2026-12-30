import Short62.Diagnostics
import Short26.LRLRRLRRLRRLLLLL
import Short26.LLRLRLLRRLLLRRL
import Short26.LRLRRLRLLLRLRLRL
import Short26.LRLRLRLRLLLRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short26
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRRLRRLRRLLLLL
def result : Record :=
  record (xs := path) proved .east seg18738 seg18739 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLRRLRRLLLLL

namespace LLRLRLLRRLLLRRL
def result : Record :=
  record (xs := path) proved .east seg19842 seg19843 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLRRLLLRRL

namespace LRLRRLRLLLRLRLRL
def result : Record :=
  record (xs := path) proved .north seg15925 seg15926 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLRLLLRLRLRL

namespace LRLRLRLRLLLRLL
def result : Record :=
  record (xs := path) proved .west seg20242 seg20243 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLRLLLRLL

def block4 : List Record := [
  LRLRRLRRLRRLLLLL.result,
  LLRLRLLRRLLLRRL.result,
  LRLRRLRLLLRLRLRL.result,
  LRLRLRLRLLLRLL.result]

end AtlasFrontier.Short26
