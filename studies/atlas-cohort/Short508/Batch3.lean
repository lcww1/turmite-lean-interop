import Short62.Diagnostics
import Short508.LLRLRRLRLLLLLLRR
import Short508.LRRRLRLRLLLLLR
import Short508.LLLLLRLLLLRLLLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short508
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRRLRLLLLLLRR
def result : Record :=
  record (xs := path) proved .south seg371817 seg371818 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLRLLLLLLRR

namespace LRRRLRLRLLLLLR
def result : Record :=
  record (xs := path) proved .south seg396597 seg396598 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRRLRLRLLLLLR

namespace LLLLLRLLLLRLLLLL
def result : Record :=
  record (xs := path) proved .south seg398005 seg398006 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRLLLLRLLLLL

def block3 : List Record := [
  LLRLRRLRLLLLLLRR.result,
  LRRRLRLRLLLLLR.result,
  LLLLLRLLLLRLLLLL.result]

end AtlasFrontier.Short508
