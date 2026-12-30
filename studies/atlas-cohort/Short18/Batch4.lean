import Short62.Diagnostics
import Short18.LLLLRRRRRLLLLLR
import Short18.LLLRLRRRRL
import Short18.LLRLRRLLLLLLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short18
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLRRRRRLLLLLR
def result : Record :=
  record (xs := path) proved .east seg149792 seg149793 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRRRRRLLLLLR

namespace LLLRLRRRRL
def result : Record :=
  record (xs := path) proved .south seg163365 seg163366 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLRRRRL

namespace LLRLRRLLLLLLRL
def result : Record :=
  record (xs := path) proved .north seg165333 seg165334 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLLLRL

def block4 : List Record := [
  LLLLRRRRRLLLLLR.result,
  LLLRLRRRRL.result,
  LLRLRRLLLLLLRL.result]

end AtlasFrontier.Short18
