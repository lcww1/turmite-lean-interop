import Short62.Diagnostics
import Short30.LLRRRLLRRLRLRLL
import Short30.LLRLRRLLLLRLRLR
import Short30.LLLRLLRLRRRLLR
import Short30.LLLLRRLRRRLLLLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short30
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLLRRLRLRLL
def result : Record :=
  record (xs := path) proved .north seg60895 seg60896 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLRRLRLRLL

namespace LLRLRRLLLLRLRLR
def result : Record :=
  record (xs := path) proved .north seg61557 seg61558 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLRLRLR

namespace LLLRLLRLRRRLLR
def result : Record :=
  record (xs := path) proved .west seg63476 seg63477 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLRRRLLR

namespace LLLLRRLRRRLLLLRL
def result : Record :=
  record (xs := path) proved .north seg62671 seg62672 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRRLRRRLLLLRL

def block4 : List Record := [
  LLRRRLLRRLRLRLL.result,
  LLRLRRLLLLRLRLR.result,
  LLLRLLRLRRRLLR.result,
  LLLLRRLRRRLLLLRL.result]

end AtlasFrontier.Short30
