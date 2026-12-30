import Short62.Diagnostics
import Short19.LRLRRRRLRRRRLR
import Short19.LLLLLLLLLLLRL
import Short19.LLRLRRLLLRLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short19
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRRRRLRRRRLR
def result : Record :=
  record (xs := path) proved .south seg229415 seg229416 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRLRRRRLR

namespace LLLLLLLLLLLRL
def result : Record :=
  record (xs := path) proved .south seg245515 seg245516 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLLLLLLRL

namespace LLRLRRLLLRLLL
def result : Record :=
  record (xs := path) proved .east seg248590 seg248591 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLRLLL

def block6 : List Record := [
  LRLRRRRLRRRRLR.result,
  LLLLLLLLLLLRL.result,
  LLRLRRLLLRLLL.result]

end AtlasFrontier.Short19
