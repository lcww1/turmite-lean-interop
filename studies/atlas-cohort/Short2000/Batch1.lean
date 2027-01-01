import Short62.Diagnostics
import Short2000.LLLLRRRRLRLLRRLL
import Short2000.LLRLLLLRLLRLLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLRRRRLRLLRRLL
def result : Record :=
  Short350.Pieces.record evidence .west seg1642322 seg1642323 rfl
end LLLLRRRRLRLLRRLL

namespace LLRLLLLRLLRLLRR
def result : Record :=
  Short350.Pieces.record evidence .north seg1658853 seg1658854 rfl
end LLRLLLLRLLRLLRR

def block1 : List Record := [
  LLLLRRRRLRLLRRLL.result,
  LLRLLLLRLLRLLRR.result]

end AtlasFrontier.Short2000
