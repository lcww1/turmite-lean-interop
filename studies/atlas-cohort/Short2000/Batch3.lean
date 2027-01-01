import Short62.Diagnostics
import Short2000.LLRRRLLRLLRLRLLR
import Short2000.LLRLLLRLLRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLLRLLRLRLLR
def result : Record :=
  record (xs := path) proved .north seg1696841 seg1696842 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLRLLRLRLLR

namespace LLRLLLRLLRLRR
def result : Record :=
  Short350.Pieces.record evidence .north seg1707753 seg1707754 rfl
end LLRLLLRLLRLRR

def block3 : List Record := [
  LLRRRLLRLLRLRLLR.result,
  LLRLLLRLLRLRR.result]

end AtlasFrontier.Short2000
