import Short62.Diagnostics
import Short30.LLLLRLRLRLLR
import Short30.LLLLLLLRLRLLR
import Short30.LLRLRRLLLLRRRRRR
import Short30.LLRLRRLLLRLLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short30
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLRLRLRLLR
def result : Record :=
  record (xs := path) proved .north seg69891 seg69892 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLRLRLLR

namespace LLLLLLLRLRLLR
def result : Record :=
  record (xs := path) proved .north seg71059 seg71060 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLLRLRLLR

namespace LLRLRRLLLLRRRRRR
def result : Record :=
  record (xs := path) proved .north seg70797 seg70798 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLRRRRRR

namespace LLRLRRLLLRLLR
def result : Record :=
  record (xs := path) proved .north seg74379 seg74380 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLRLLR

def block5 : List Record := [
  LLLLRLRLRLLR.result,
  LLLLLLLRLRLLR.result,
  LLRLRRLLLLRRRRRR.result,
  LLRLRRLLLRLLR.result]

end AtlasFrontier.Short30
