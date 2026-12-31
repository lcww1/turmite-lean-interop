import Short62.Diagnostics
import Short350.LLLRLRRLRRLLLR
import Short350.LLRLRRLLLLLLLRRL
import Short350.LLLLLRLLRRRLLLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short350
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLRRLRRLLLR
def result : Record :=
  record (xs := path) proved .north seg250759 seg250760 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLRRLRRLLLR

namespace LLRLRRLLLLLLLRRL
def result : Record :=
  record (xs := path) proved .east seg256342 seg256343 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLLLLRRL

namespace LLLLLRLLRRRLLLRL
def result : Record :=
  record (xs := path) proved .south seg260899 seg260900 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRLLRRRLLLRL

def block1 : List Record := [
  LLLRLRRLRRLLLR.result,
  LLRLRRLLLLLLLRRL.result,
  LLLLLRLLRRRLLLRL.result]

end AtlasFrontier.Short350
