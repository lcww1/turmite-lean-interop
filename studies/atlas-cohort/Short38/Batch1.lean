import Short62.Diagnostics
import Short38.LLRRRLLLLLLLL
import Short38.LRLRLRLRLRLRL
import Short38.LRLLRLRRLLLRRRR
import Short38.LLLRRRLLRRRLRLLR
import Short38.LRLRLRLRLRRL
import Short38.LRLRRLRLLRRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short38
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLLLLLLLL
def result : Record :=
  record (xs := path) proved .south seg4711 seg4712 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLLLLLLL

namespace LRLRLRLRLRLRL
def result : Record :=
  record (xs := path) proved .east seg4394 seg4395 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLRLRLRL

namespace LRLLRLRRLLLRRRR
def result : Record :=
  record (xs := path) proved .west seg5136 seg5137 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLLRLRRLLLRRRR

namespace LLLRRRLLRRRLRLLR
def result : Record :=
  record (xs := path) proved .west seg4850 seg4851 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLLRRRLRLLR

namespace LRLRLRLRLRRL
def result : Record :=
  record (xs := path) proved .west seg5404 seg5405 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLRLRRL

namespace LRLRRLRLLRRLL
def result : Record :=
  record (xs := path) proved .south seg5099 seg5100 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLRLLRRLL

def block1 : List Record := [
  LLRRRLLLLLLLL.result,
  LRLRLRLRLRLRL.result,
  LRLLRLRRLLLRRRR.result,
  LLLRRRLLRRRLRLLR.result,
  LRLRLRLRLRRL.result,
  LRLRRLRLLRRLL.result]

end AtlasFrontier.Short38
