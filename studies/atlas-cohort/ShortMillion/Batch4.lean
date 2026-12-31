import Short62.Diagnostics
import ShortMillion.LLRLRLLLLRLLLLLL
import ShortMillion.LRLRLLLRRLRRLRRL
import ShortMillion.LLLRLLRLLRLRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.ShortMillion
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLLLLRLLLLLL
def result : Record :=
  record (xs := path) proved .north seg815687 seg815688 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLLLRLLLLLL

namespace LRLRLLLRRLRRLRRL
def result : Record :=
  Short350.Pieces.record evidence .south seg820315 seg820316 rfl
end LRLRLLLRRLRRLRRL

namespace LLLRLLRLLRLRLL
def result : Record :=
  record (xs := path) proved .west seg840928 seg840929 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLLRLRLL

def block4 : List Record := [
  LLRLRLLLLRLLLLLL.result,
  LRLRLLLRRLRRLRRL.result,
  LLLRLLRLLRLRLL.result]

end AtlasFrontier.ShortMillion
