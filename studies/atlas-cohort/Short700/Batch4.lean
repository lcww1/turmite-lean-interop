import Short62.Diagnostics
import Short700.LLRLRRLRLLLLLLR
import Short700.LLLRRRLLRRRLLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short700
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRRLRLLLLLLR
def result : Record :=
  record (xs := path) proved .north seg572889 seg572890 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLRLLLLLLR

namespace LLLRRRLLRRRLLLL
def result : Record :=
  record (xs := path) proved .south seg587077 seg587078 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLLRRRLLLL

def block4 : List Record := [
  LLRLRRLRLLLLLLR.result,
  LLLRRRLLRRRLLLL.result]

end AtlasFrontier.Short700
