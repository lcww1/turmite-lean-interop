import Short62.Diagnostics
import Short350.LRLRLLLRRLRRLRRR
import Short350.LLRLLLRLLRLLRLRL
import Short350.LRRRRLRRRLLRRRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short350
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRLLLRRLRRLRRR
def result : Record :=
  record (xs := path) proved .east seg308428 seg308429 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLLLRRLRRLRRR

namespace LLRLLLRLLRLLRLRL
def result : Record :=
  record (xs := path) proved .west seg310478 seg310479 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLLLRLLRLLRLRL

namespace LRRRRLRRRLLRRRLR
def result : Record :=
  record (xs := path) proved .east seg320392 seg320393 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRRRLRRRLLRRRLR

def block7 : List Record := [
  LRLRLLLRRLRRLRRR.result,
  LLRLLLRLLRLLRLRL.result,
  LRRRRLRRRLLRRRLR.result]

end AtlasFrontier.Short350
