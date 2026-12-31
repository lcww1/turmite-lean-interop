import Short62.Diagnostics
import Short350.LLLLLRRLRRLR
import Short350.LRRLRLRRLRLLRLLR
import Short350.LRRLRLLRLRLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short350
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLLRRLRRLR
def result : Record :=
  record (xs := path) proved .north seg267323 seg267324 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRRLRRLR

namespace LRRLRLRRLRLLRLLR
def result : Record :=
  record (xs := path) proved .west seg275620 seg275621 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRLRLRRLRLLRLLR

namespace LRRLRLLRLRLRL
def result : Record :=
  record (xs := path) proved .south seg277095 seg277096 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRLRLLRLRLRL

def block2 : List Record := [
  LLLLLRRLRRLR.result,
  LRRLRLRRLRLLRLLR.result,
  LRRLRLLRLRLRL.result]

end AtlasFrontier.Short350
