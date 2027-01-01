import Short62.Diagnostics
import Short1600.LLRRLRLRLLLRRL
import Short1600.LRRLLLRLLLRLLRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1600
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRLRLRLLLRRL
def result : Record :=
  Short350.Pieces.record evidence .west seg1561610 seg1561611 rfl
end LLRRLRLRLLLRRL

namespace LRRLLLRLLLRLLRLL
def result : Record :=
  record (xs := path) proved .south seg1596569 seg1596570 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRLLLRLLLRLLRLL

def block8 : List Record := [
  LLRRLRLRLLLRRL.result,
  LRRLLLRLLLRLLRLL.result]

end AtlasFrontier.Short1600
