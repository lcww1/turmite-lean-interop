import Short62.Diagnostics
import Short16.LLRRRLLLRRRLR
import Short16.LLRLRLRRRLLRRLRR
import Short16.LLLRLLRLRLRRRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short16
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLLLRRRLR
def result : Record :=
  record (xs := path) proved .east seg115214 seg115215 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLLRRRLR

namespace LLRLRLRRRLLRRLRR
def result : Record :=
  record (xs := path) proved .north seg109033 seg109034 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLRRRLLRRLRR

namespace LLLRLLRLRLRRRLL
def result : Record :=
  record (xs := path) proved .north seg117529 seg117530 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLRLRRRLL

def block4 : List Record := [
  LLRRRLLLRRRLR.result,
  LLRLRLRRRLLRRLRR.result,
  LLLRLLRLRLRRRLL.result]

end AtlasFrontier.Short16
