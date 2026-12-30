import Short62.Diagnostics
import Short19.LRLRRRRLLLRRRLR
import Short19.LRLRLRRLLLRLRRL
import Short19.LRLLRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short19
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRRRRLLLRRRLR
def result : Record :=
  record (xs := path) proved .west seg186646 seg186647 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRLLLRRRLR

namespace LRLRLRRLLLRLRRL
def result : Record :=
  record (xs := path) proved .east seg187170 seg187171 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLLLRLRRL

namespace LRLLRRL
def result : Record :=
  record (xs := path) proved .south seg192631 seg192632 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLLRRL

def block2 : List Record := [
  LRLRRRRLLLRRRLR.result,
  LRLRLRRLLLRLRRL.result,
  LRLLRRL.result]

end AtlasFrontier.Short19
