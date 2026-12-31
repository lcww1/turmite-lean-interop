import Short62.Diagnostics
import Short508.LLRRLRRRRRLRRL
import Short508.LRRRRRLRRRRLLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short508
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRLRRRRRLRRL
def result : Record :=
  record (xs := path) proved .east seg493790 seg493791 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLRRRRRLRRL

namespace LRRRRRLRRRRLLLL
def result : Record :=
  record (xs := path) proved .north seg498199 seg498200 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRRRRLRRRRLLLL

def block8 : List Record := [
  LLRRLRRRRRLRRL.result,
  LRRRRRLRRRRLLLL.result]

end AtlasFrontier.Short508
