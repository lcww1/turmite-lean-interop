import Short62.Diagnostics
import Short26.LLLRLLRLRLRRRLRR
import Short26.LLRLRRLLLLRLR
import Short26.LLLLRLRLLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short26
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLLRLRLRRRLRR
def result : Record :=
  record (xs := path) proved .west seg21270 seg21271 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLRLRRRLRR

namespace LLRLRRLLLLRLR
def result : Record :=
  record (xs := path) proved .west seg21490 seg21491 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLRLR

namespace LLLLRLRLLRL
def result : Record :=
  record (xs := path) proved .east seg22326 seg22327 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLRLLRL

def block5 : List Record := [
  LLLRLLRLRLRRRLRR.result,
  LLRLRRLLLLRLR.result,
  LLLLRLRLLRL.result]

end AtlasFrontier.Short26
