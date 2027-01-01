import Short62.Diagnostics
import Short3000.LRLRRLLLRLLLRRL
import Short3000.LLRLLLLRLLRRRRRL
import Short3000.LRRLRLLLRRRLLLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short3000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRRLLLRLLLRRL
def result : Record :=
  Short350.Pieces.record evidence .west seg2620688 seg2620689 rfl
end LRLRRLLLRLLLRRL

namespace LLRLLLLRLLRRRRRL
def result : Record :=
  Short350.Pieces.record evidence .south seg2655233 seg2655234 rfl
end LLRLLLLRLLRRRRRL

namespace LRRLRLLLRRRLLLRR
def result : Record :=
  Short350.Pieces.record evidence .east seg2670568 seg2670569 rfl
end LRRLRLLLRRRLLLRR

def block2 : List Record := [
  LRLRRLLLRLLLRRL.result,
  LLRLLLLRLLRRRRRL.result,
  LRRLRLLLRRRLLLRR.result]

end AtlasFrontier.Short3000
