import Short62.Diagnostics
import Short2500.LRLRRLRLRLLLR
import Short2500.LLLRLLRRLRLLLRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2500
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRRLRLRLLLR
def result : Record :=
  Short350.Pieces.record evidence .west seg2097666 seg2097667 rfl
end LRLRRLRLRLLLR

namespace LLLRLLRRLRLLLRRL
def result : Record :=
  Short350.Pieces.record evidence .west seg2110632 seg2110633 rfl
end LLLRLLRRLRLLLRRL

def block1 : List Record := [
  LRLRRLRLRLLLR.result,
  LLLRLLRRLRLLLRRL.result]

end AtlasFrontier.Short2500
