import Short62.Diagnostics
import Short3500.LLLRLLRLRRRLLL
import Short3500.LLLLRRRRRLLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short3500
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLLRLRRRLLL
def result : Record :=
  Short350.Pieces.record evidence .west seg3100432 seg3100433 rfl
end LLLRLLRLRRRLLL

namespace LLLLRRRRRLLLL
def result : Record :=
  Short350.Pieces.record evidence .north seg3118989 seg3118990 rfl
end LLLLRRRRRLLLL

def block1 : List Record := [
  LLLRLLRLRRRLLL.result,
  LLLLRRRRRLLLL.result]

end AtlasFrontier.Short3500
