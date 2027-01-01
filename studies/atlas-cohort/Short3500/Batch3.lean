import Short62.Diagnostics
import Short3500.LLRLRLLRRLLLRRRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short3500
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLLRRLLLRRRR
def result : Record :=
  Short350.Pieces.record evidence .west seg3264380 seg3264381 rfl
end LLRLRLLRRLLLRRRR

def block3 : List Record := [
  LLRLRLLRRLLLRRRR.result]

end AtlasFrontier.Short3500
