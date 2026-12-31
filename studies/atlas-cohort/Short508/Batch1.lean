import Short62.Diagnostics
import Short508.LLRRRLRRLLRRLRLL
import Short508.LLRRLRRRLLLRRL
import Short508.LLRLRRLLLLLLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short508
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRRLLRRLRLL
def result : Record :=
  record (xs := path) proved .north seg353463 seg353464 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRRLLRRLRLL

namespace LLRRLRRRLLLRRL
def result : Record :=
  record (xs := path) proved .west seg354710 seg354711 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLRRRLLLRRL

namespace LLRLRRLLLLLLRR
def result : Record :=
  record (xs := path) proved .east seg365320 seg365321 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLLLRR

def block1 : List Record := [
  LLRRRLRRLLRRLRLL.result,
  LLRRLRRRLLLRRL.result,
  LLRLRRLLLLLLRR.result]

end AtlasFrontier.Short508
