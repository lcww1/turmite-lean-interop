import Short62.Diagnostics
import Short2000.LLLRLLLLRLLLRRRL
import Short2000.LRLRRRRLRLLRRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLLLLRLLLRRRL
def result : Record :=
  Short350.Pieces.record evidence .west seg1914248 seg1914249 rfl
end LLLRLLLLRLLLRRRL

namespace LRLRRRRLRLLRRLR
def result : Record :=
  Short350.Pieces.record evidence .north seg1924395 seg1924396 rfl
end LRLRRRRLRLLRRLR

def block6 : List Record := [
  LLLRLLLLRLLLRRRL.result,
  LRLRRRRLRLLRRLR.result]

end AtlasFrontier.Short2000
