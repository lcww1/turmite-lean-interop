import Short62.Diagnostics
import Short4000.LLRLRLLLRLRLRRRR
import Short4000.LRLRLRLRRLRLRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short4000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLLLRLRLRRRR
def result : Record :=
  Short350.Pieces.record evidence .south seg3852097 seg3852098 rfl
end LLRLRLLLRLRLRRRR

namespace LRLRLRLRRLRLRRL
def result : Record :=
  Short350.Pieces.record evidence .east seg3945354 seg3945355 rfl
end LRLRLRLRRLRLRRL

def block6 : List Record := [
  LLRLRLLLRLRLRRRR.result,
  LRLRLRLRRLRLRRL.result]

end AtlasFrontier.Short4000
