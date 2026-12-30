import Short62.Diagnostics
import Short18.LLLLLRRRLLL
import Short18.LRLRRRLLLRRLRRL
import Short18.LLRLRLLLRLLLLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short18
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLLRRRLLL
def result : Record :=
  record (xs := path) proved .north seg143355 seg143356 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRRRLLL

namespace LRLRRRLLLRRLRRL
def result : Record :=
  record (xs := path) proved .south seg143395 seg143396 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRLLLRRLRRL

namespace LLRLRLLLRLLLLLL
def result : Record :=
  record (xs := path) proved .north seg145321 seg145322 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLLRLLLLLL

def block3 : List Record := [
  LLLLLRRRLLL.result,
  LRLRRRLLLRRLRRL.result,
  LLRLRLLLRLLLLLL.result]

end AtlasFrontier.Short18
