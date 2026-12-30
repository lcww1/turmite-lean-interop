import Short62.Diagnostics
import Short30.LLRRRLRLRLLRRRR
import Short30.LLLLRRRLRRLRLLRL
import Short30.LLLLLLRRRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short30
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRLRLLRRRR
def result : Record :=
  record (xs := path) proved .north seg57339 seg57340 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLRLLRRRR

namespace LLLLRRRLRRLRLLRL
def result : Record :=
  record (xs := path) proved .north seg58673 seg58674 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRRRLRRLRLLRL

namespace LLLLLLRRRLL
def result : Record :=
  record (xs := path) proved .south seg59425 seg59426 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLRRRLL

def block3 : List Record := [
  LLRRRLRLRLLRRRR.result,
  LLLLRRRLRRLRLLRL.result,
  LLLLLLRRRLL.result]

end AtlasFrontier.Short30
