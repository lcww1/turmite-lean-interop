import Short62.Diagnostics
import Short19.LRRRLRRLLLLRRRL
import Short19.LLLRLLRLLRLRLRR
import Short19.LLRLRRLLLLLLLLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short19
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRRRLRRLLLLRRRL
def result : Record :=
  record (xs := path) proved .west seg209696 seg209697 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRRLRRLLLLRRRL

namespace LLLRLLRLLRLRLRR
def result : Record :=
  record (xs := path) proved .west seg221030 seg221031 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLLRLRLRR

namespace LLRLRRLLLLLLLLRR
def result : Record :=
  record (xs := path) proved .north seg222101 seg222102 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLLLLLRR

def block4 : List Record := [
  LRRRLRRLLLLRRRL.result,
  LLLRLLRLLRLRLRR.result,
  LLRLRRLLLLLLLLRR.result]

end AtlasFrontier.Short19
