import Short62.Diagnostics
import Short3500.LLRLLLRLRRRLRL
import Short3500.LLRLRRLLLRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short3500
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLLLRLRRRLRL
def result : Record :=
  Short350.Pieces.record evidence .south seg3147105 seg3147106 rfl
end LLRLLLRLRRRLRL

namespace LLRLRRLLLRLRR
def result : Record :=
  Short350.Pieces.record evidence .west seg3242096 seg3242097 rfl
end LLRLRRLLLRLRR

def block2 : List Record := [
  LLRLLLRLRRRLRL.result,
  LLRLRRLLLRLRR.result]

end AtlasFrontier.Short3500
