import Short62.Diagnostics
import Short700.LLRLRLLLRLRLRR
import Short700.LRLRLLLRRLRRRRRR
import Short700.LLLRLRRRLRLRRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short700
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLLLRLRLRR
def result : Record :=
  record (xs := path) proved .south seg508449 seg508450 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLLRLRLRR

namespace LRLRLLLRRLRRRRRR
def result : Record :=
  record (xs := path) proved .south seg507089 seg507090 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLLLRRLRRRRRR

namespace LLLRLRRRLRLRRLR
def result : Record :=
  record (xs := path) proved .north seg522687 seg522688 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLRRRLRLRRLR

def block1 : List Record := [
  LLRLRLLLRLRLRR.result,
  LRLRLLLRRLRRRRRR.result,
  LLLRLRRRLRLRRLR.result]

end AtlasFrontier.Short700
