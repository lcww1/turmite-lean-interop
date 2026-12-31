import Short62.Diagnostics
import Short700.LLRRRLRLLLLRLLL
import Short700.LLLLLRLLLLLLRRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short700
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRLLLLRLLL
def result : Record :=
  record (xs := path) proved .north seg587575 seg587576 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLLLRLLL

namespace LLLLLRLLLLLLRRLR
def result : Record :=
  record (xs := path) proved .west seg596102 seg596103 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRLLLLLLRRLR

def block5 : List Record := [
  LLRRRLRLLLLRLLL.result,
  LLLLLRLLLLLLRRLR.result]

end AtlasFrontier.Short700
