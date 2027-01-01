import Short62.Diagnostics
import Short2500.LRRRLRRLLLRRRR
import Short2500.LLRRRLRLRLLLLRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2500
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRRRLRRLLLRRRR
def result : Record :=
  Short350.Pieces.record evidence .east seg2427952 seg2427953 rfl
end LRRRLRRLLLRRRR

namespace LLRRRLRLRLLLLRLR
def result : Record :=
  Short350.Pieces.record evidence .east seg2489944 seg2489945 rfl
end LLRRRLRLRLLLLRLR

def block6 : List Record := [
  LRRRLRRLLLRRRR.result,
  LLRRRLRLRLLLLRLR.result]

end AtlasFrontier.Short2500
