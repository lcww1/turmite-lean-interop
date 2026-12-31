import Short62.Diagnostics
import Short350.LRLRRLRRRLRRRLR
import Short350.LRLRLRLRLLLLL
import Short350.LLLRLLLLRLRLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short350
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRRLRRRLRRRLR
def result : Record :=
  record (xs := path) proved .south seg302047 seg302048 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLRRRLRRRLR

namespace LRLRLRLRLLLLL
def result : Record :=
  record (xs := path) proved .north seg302645 seg302646 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLRLLLLL

namespace LLLRLLLLRLRLRL
def result : Record :=
  record (xs := path) proved .east seg303490 seg303491 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLLLRLRLRL

def block5 : List Record := [
  LRLRRLRRRLRRRLR.result,
  LRLRLRLRLLLLL.result,
  LLLRLLLLRLRLRL.result]

end AtlasFrontier.Short350
