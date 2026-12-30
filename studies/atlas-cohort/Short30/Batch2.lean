import Short62.Diagnostics
import Short30.LLLLRRRL
import Short30.LLRLRRLLLLLRR
import Short30.LLRLRLLRRLLLLRRR
import Short30.LLLLRLLRRLLRLRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short30
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLRRRL
def result : Record :=
  record (xs := path) proved .north seg55911 seg55912 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRRRL

namespace LLRLRRLLLLLRR
def result : Record :=
  record (xs := path) proved .north seg56707 seg56708 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLLRR

namespace LLRLRLLRRLLLLRRR
def result : Record :=
  record (xs := path) proved .west seg57712 seg57713 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLRRLLLLRRR

namespace LLLLRLLRRLLRLRLL
def result : Record :=
  record (xs := path) proved .north seg57657 seg57658 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLRRLLRLRLL

def block2 : List Record := [
  LLLLRRRL.result,
  LLRLRRLLLLLRR.result,
  LLRLRLLRRLLLLRRR.result,
  LLLLRLLRRLLRLRLL.result]

end AtlasFrontier.Short30
