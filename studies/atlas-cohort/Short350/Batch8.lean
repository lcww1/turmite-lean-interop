import Short62.Diagnostics
import Short350.LLRLRLRLLLRRLLR
import Short350.LLLLLLRLLLRRLR
import Short350.LLRLRRLLLRLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short350
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLRLLLRRLLR
def result : Record :=
  record (xs := path) proved .south seg321403 seg321404 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLRLLLRRLLR

namespace LLLLLLRLLLRRLR
def result : Record :=
  record (xs := path) proved .west seg326204 seg326205 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLRLLLRRLR

namespace LLRLRRLLLRLRL
def result : Record :=
  record (xs := path) proved .west seg330292 seg330293 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLRLRL

def block8 : List Record := [
  LLRLRLRLLLRRLLR.result,
  LLLLLLRLLLRRLR.result,
  LLRLRRLLLRLRL.result]

end AtlasFrontier.Short350
