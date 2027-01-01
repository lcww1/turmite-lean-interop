import Short62.Diagnostics
import Short3000.LLRRRRLRLLLLR
import Short3000.LLRLRLLRRLLLLRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short3000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRRLRLLLLR
def result : Record :=
  Short350.Pieces.record evidence .west seg2574914 seg2574915 rfl
end LLRRRRLRLLLLR

namespace LLRLRLLRRLLLLRLL
def result : Record :=
  Short350.Pieces.record evidence .south seg2587497 seg2587498 rfl
end LLRLRLLRRLLLLRLL

def block1 : List Record := [
  LLRRRRLRLLLLR.result,
  LLRLRLLRRLLLLRLL.result]

end AtlasFrontier.Short3000
