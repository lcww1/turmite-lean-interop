import Short62.Diagnostics
import Short2500.LLRRLLRRLLRLLLL
import Short2500.LRLRLRLRLLLRRRL
import Short2500.LRLRRLRLRRLRLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2500
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRLLRRLLRLLLL
def result : Record :=
  Short350.Pieces.record evidence .north seg2131457 seg2131458 rfl
end LLRRLLRRLLRLLLL

namespace LRLRLRLRLLLRRRL
def result : Record :=
  Short350.Pieces.record evidence .east seg2133278 seg2133279 rfl
end LRLRLRLRLLLRRRL

namespace LRLRRLRLRRLRLRL
def result : Record :=
  Short350.Pieces.record evidence .west seg2142290 seg2142291 rfl
end LRLRRLRLRRLRLRL

def block2 : List Record := [
  LLRRLLRRLLRLLLL.result,
  LRLRLRLRLLLRRRL.result,
  LRLRRLRLRRLRLRL.result]

end AtlasFrontier.Short2500
