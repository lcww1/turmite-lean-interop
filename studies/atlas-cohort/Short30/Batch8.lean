import Short62.Diagnostics
import Short30.LLLRRRLLRRRLL
import Short30.LLLLLRLLLRRLR
import Short30.LLRLLLRRRLLLL
import Short30.LLLRRRLLRRRLLLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short30
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRRRLLRRRLL
def result : Record :=
  record (xs := path) proved .north seg86275 seg86276 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLLRRRLL

namespace LLLLLRLLLRRLR
def result : Record :=
  record (xs := path) proved .north seg89621 seg89622 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRLLLRRLR

namespace LLRLLLRRRLLLL
def result : Record :=
  record (xs := path) proved .west seg92352 seg92353 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLLLRRRLLLL

namespace LLLRRRLLRRRLLLLL
def result : Record :=
  record (xs := path) proved .south seg97601 seg97602 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLLRRRLLLLL

def block8 : List Record := [
  LLLRRRLLRRRLL.result,
  LLLLLRLLLRRLR.result,
  LLRLLLRRRLLLL.result,
  LLLRRRLLRRRLLLLL.result]

end AtlasFrontier.Short30
