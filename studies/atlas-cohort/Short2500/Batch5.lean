import Short62.Diagnostics
import Short2500.LLRLRLLRRLLLRRR
import Short2500.LRLRLRRLLRLLRLLR
import Short2500.LLLLLLLLLLLLRRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2500
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLLRRLLLRRR
def result : Record :=
  Short350.Pieces.record evidence .north seg2341621 seg2341622 rfl
end LLRLRLLRRLLLRRR

namespace LRLRLRRLLRLLRLLR
def result : Record :=
  Short350.Pieces.record evidence .east seg2417342 seg2417343 rfl
end LRLRLRRLLRLLRLLR

namespace LLLLLLLLLLLLRRLR
def result : Record :=
  Short350.Pieces.record evidence .west seg2417576 seg2417577 rfl
end LLLLLLLLLLLLRRLR

def block5 : List Record := [
  LLRLRLLRRLLLRRR.result,
  LRLRLRRLLRLLRLLR.result,
  LLLLLLLLLLLLRRLR.result]

end AtlasFrontier.Short2500
