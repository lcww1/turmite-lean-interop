import Short62.Diagnostics
import Short1300.LLRLRRLRLLLLLRRR
import Short1300.LLLLRLLRLLLLRRLR
import Short1300.LLLRLRRLLRRLRLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1300
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRRLRLLLLLRRR
def result : Record :=
  record (xs := path) proved .west seg1082042 seg1082043 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLRLLLLLRRR

namespace LLLLRLLRLLLLRRLR
def result : Record :=
  record (xs := path) proved .east seg1084958 seg1084959 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLRLLLLRRLR

namespace LLLRLRRLLRRLRLRL
def result : Record :=
  record (xs := path) proved .east seg1095610 seg1095611 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLRRLLRRLRLRL

def block2 : List Record := [
  LLRLRRLRLLLLLRRR.result,
  LLLLRLLRLLLLRRLR.result,
  LLLRLRRLLRRLRLRL.result]

end AtlasFrontier.Short1300
