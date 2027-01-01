import Short62.Diagnostics
import Short1600.LLRLRLLRRLLLLR
import Short1600.LLRLRRLRLLLRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1600
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLLRRLLLLR
def result : Record :=
  record (xs := path) proved .west seg1380058 seg1380059 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLRRLLLLR

namespace LLRLRRLRLLLRRL
def result : Record :=
  Short350.Pieces.record evidence .north seg1395175 seg1395176 rfl
end LLRLRRLRLLLRRL

def block3 : List Record := [
  LLRLRLLRRLLLLR.result,
  LLRLRRLRLLLRRL.result]

end AtlasFrontier.Short1600
