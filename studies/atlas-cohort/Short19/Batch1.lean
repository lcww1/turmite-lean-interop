import Short62.Diagnostics
import Short19.LLLLRLLLRLRLRLL
import Short19.LRLRRRRLRRRLRRR
import Short19.LLRLRRLLLLLRLLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short19
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLRLLLRLRLRLL
def result : Record :=
  record (xs := path) proved .north seg176245 seg176246 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLLRLRLRLL

namespace LRLRRRRLRRRLRRR
def result : Record :=
  record (xs := path) proved .west seg185762 seg185763 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRLRRRLRRR

namespace LLRLRRLLLLLRLLRR
def result : Record :=
  record (xs := path) proved .east seg185848 seg185849 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLLRLLRR

def block1 : List Record := [
  LLLLRLLLRLRLRLL.result,
  LRLRRRRLRRRLRRR.result,
  LLRLRRLLLLLRLLRR.result]

end AtlasFrontier.Short19
