import Short62.Diagnostics
import Short508.LLLRLLRLLRRLRRRR
import Short508.LRLRRRLRRLLLL
import Short508.LRLRLRLRRLRRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short508
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLLRLLRRLRRRR
def result : Record :=
  record (xs := path) proved .east seg476230 seg476231 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLLRRLRRRR

namespace LRLRRRLRRLLLL
def result : Record :=
  record (xs := path) proved .north seg481539 seg481540 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRLRRLLLL

namespace LRLRLRLRRLRRLL
def result : Record :=
  record (xs := path) proved .east seg485528 seg485529 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLRRLRRLL

def block7 : List Record := [
  LLLRLLRLLRRLRRRR.result,
  LRLRRRLRRLLLL.result,
  LRLRLRLRRLRRLL.result]

end AtlasFrontier.Short508
