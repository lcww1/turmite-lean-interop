import Short62.Diagnostics
import Short700.LLRLRRLRLLLLRLLL
import Short700.LLRLRRLLLLLLLLR
import Short700.LLRRRLRLRLRLRRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short700
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRRLRLLLLRLLL
def result : Record :=
  record (xs := path) proved .north seg629809 seg629810 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLRLLLLRLLL

namespace LLRLRRLLLLLLLLR
def result : Record :=
  record (xs := path) proved .north seg635365 seg635366 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLLLLLR

namespace LLRRRLRLRLRLRRLR
def result : Record :=
  record (xs := path) proved .south seg651969 seg651970 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLRLRLRRLR

def block7 : List Record := [
  LLRLRRLRLLLLRLLL.result,
  LLRLRRLLLLLLLLR.result,
  LLRRRLRLRLRLRRLR.result]

end AtlasFrontier.Short700
