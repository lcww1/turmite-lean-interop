import Short62.Diagnostics
import Short350.LLLRRRLRLLRLLLRR
import Short350.LLRLRRLLLLLRRRRR
import Short350.LLLLLRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short350
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRRRLRLLRLLLRR
def result : Record :=
  record (xs := path) proved .south seg340747 seg340748 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLRLLRLLLRR

namespace LLRLRRLLLLLRRRRR
def result : Record :=
  record (xs := path) proved .north seg343751 seg343752 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLLRRRRR

namespace LLLLLRLRR
def result : Record :=
  record (xs := path) proved .west seg348706 seg348707 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRLRR

def block9 : List Record := [
  LLLRRRLRLLRLLLRR.result,
  LLRLRRLLLLLRRRRR.result,
  LLLLLRLRR.result]

end AtlasFrontier.Short350
