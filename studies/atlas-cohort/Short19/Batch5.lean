import Short62.Diagnostics
import Short19.LLLRRLRLLLLLLLRL
import Short19.LLRRLRLLRLRLLRLR
import Short19.LRLRRRLLLRRRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short19
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRRLRLLLLLLLRL
def result : Record :=
  record (xs := path) proved .west seg222488 seg222489 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRLRLLLLLLLRL

namespace LLRRLRLLRLRLLRLR
def result : Record :=
  record (xs := path) proved .south seg223309 seg223310 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLRLLRLRLLRLR

namespace LRLRRRLLLRRRLRR
def result : Record :=
  record (xs := path) proved .north seg224307 seg224308 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRLLLRRRLRR

def block5 : List Record := [
  LLLRRLRLLLLLLLRL.result,
  LLRRLRLLRLRLLRLR.result,
  LRLRRRLLLRRRLRR.result]

end AtlasFrontier.Short19
