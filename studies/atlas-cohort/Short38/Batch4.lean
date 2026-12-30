import Short62.Diagnostics
import Short38.LLRRRLRLLRLLRRRL
import Short38.LLRRRLRRRRLRRRLR
import Short38.LLLLLRLLLRLRRLR
import Short38.LLRLRRLLLLRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short38
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRLLRLLRRRL
def result : Record :=
  record (xs := path) proved .north seg7937 seg7938 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRLLRRRL

namespace LLRRRLRRRRLRRRLR
def result : Record :=
  record (xs := path) proved .east seg6898 seg6899 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRRRRLRRRLR

namespace LLLLLRLLLRLRRLR
def result : Record :=
  record (xs := path) proved .east seg8274 seg8275 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRLLLRLRRLR

namespace LLRLRRLLLLRLRR
def result : Record :=
  record (xs := path) proved .south seg9517 seg9518 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLRLRR

def block4 : List Record := [
  LLRRRLRLLRLLRRRL.result,
  LLRRRLRRRRLRRRLR.result,
  LLLLLRLLLRLRRLR.result,
  LLRLRRLLLLRLRR.result]

end AtlasFrontier.Short38
