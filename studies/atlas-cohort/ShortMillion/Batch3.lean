import Short62.Diagnostics
import ShortMillion.LRLRLRRLLLRRLLR
import ShortMillion.LLLLRLLLLLRRRL
import ShortMillion.LLRLRLLLRLLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.ShortMillion
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRLRRLLLRRLLR
def result : Record :=
  record (xs := path) proved .north seg792565 seg792566 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLLLRRLLR

namespace LLLLRLLLLLRRRL
def result : Record :=
  record (xs := path) proved .north seg794419 seg794420 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLLLLRRRL

namespace LLRLRLLLRLLLL
def result : Record :=
  record (xs := path) proved .south seg798613 seg798614 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLLRLLLL

def block3 : List Record := [
  LRLRLRRLLLRRLLR.result,
  LLLLRLLLLLRRRL.result,
  LLRLRLLLRLLLL.result]

end AtlasFrontier.ShortMillion
