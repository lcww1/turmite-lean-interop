import Short62.Diagnostics
import Short700.LLRRRLRRLLLRL
import Short700.LRLRLRRLLLRLRL
import Short700.LRRLRLLLLRRRRRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short700
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRRLLLRL
def result : Record :=
  record (xs := path) proved .east seg616796 seg616797 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRRLLLRL

namespace LRLRLRRLLLRLRL
def result : Record :=
  record (xs := path) proved .east seg618478 seg618479 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLLLRLRL

namespace LRRLRLLLLRRRRRLR
def result : Record :=
  record (xs := path) proved .east seg620782 seg620783 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRLRLLLLRRRRRLR

def block6 : List Record := [
  LLRRRLRRLLLRL.result,
  LRLRLRRLLLRLRL.result,
  LRRLRLLLLRRRRRLR.result]

end AtlasFrontier.Short700
