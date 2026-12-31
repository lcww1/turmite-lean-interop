import Short62.Diagnostics
import Short350.LLRLRRLLLRRLRLL
import Short350.LLRLRLRRRLLRR
import Short350.LLRLRRLRLLLLLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short350
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRRLLLRRLRLL
def result : Record :=
  record (xs := path) proved .north seg281883 seg281884 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLRRLRLL

namespace LLRLRLRRRLLRR
def result : Record :=
  record (xs := path) proved .north seg288481 seg288482 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLRRRLLRR

namespace LLRLRRLRLLLLLLL
def result : Record :=
  record (xs := path) proved .south seg289211 seg289212 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLRLLLLLLL

def block3 : List Record := [
  LLRLRRLLLRRLRLL.result,
  LLRLRLRRRLLRR.result,
  LLRLRRLRLLLLLLL.result]

end AtlasFrontier.Short350
