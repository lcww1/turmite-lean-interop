import Short62.Diagnostics
import Short4000.LLRLRLLLRRRLRLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short4000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLLLRRRLRLLL
def result : Record :=
  Short350.Pieces.record evidence .south seg3809595 seg3809596 rfl
end LLRLRLLLRRRLRLLL

def block5 : List Record := [
  LLRLRLLLRRRLRLLL.result]

end AtlasFrontier.Short4000
