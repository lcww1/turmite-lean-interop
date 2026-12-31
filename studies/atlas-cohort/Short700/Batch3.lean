import Short62.Diagnostics
import Short700.LLLRLLRLRRLRLRLL
import Short700.LLLLRLLRRLRRLLLR
import Short700.LLRLRLLLRRLLRLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short700
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLLRLRRLRLRLL
def result : Record :=
  record (xs := path) proved .north seg558921 seg558922 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLRRLRLRLL

namespace LLLLRLLRRLRRLLLR
def result : Record :=
  record (xs := path) proved .south seg562461 seg562462 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLRRLRRLLLR

namespace LLRLRLLLRRLLRLLL
def result : Record :=
  record (xs := path) proved .east seg570502 seg570503 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLLRRLLRLLL

def block3 : List Record := [
  LLLRLLRLRRLRLRLL.result,
  LLLLRLLRRLRRLLLR.result,
  LLRLRLLLRRLLRLLL.result]

end AtlasFrontier.Short700
