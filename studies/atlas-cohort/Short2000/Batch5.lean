import Short62.Diagnostics
import Short2000.LLLRLRRLRRLLRL
import Short2000.LRLRRRLRRLRLRRR
import Short2000.LLRLRRLRLLLRRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLRRLRRLLRL
def result : Record :=
  Short350.Pieces.record evidence .north seg1845507 seg1845508 rfl
end LLLRLRRLRRLLRL

namespace LRLRRRLRRLRLRRR
def result : Record :=
  Short350.Pieces.record evidence .east seg1855098 seg1855099 rfl
end LRLRRRLRRLRLRRR

namespace LLRLRRLRLLLRRLL
def result : Record :=
  Short350.Pieces.record evidence .east seg1872042 seg1872043 rfl
end LLRLRRLRLLLRRLL

def block5 : List Record := [
  LLLRLRRLRRLLRL.result,
  LRLRRRLRRLRLRRR.result,
  LLRLRRLRLLLRRLL.result]

end AtlasFrontier.Short2000
