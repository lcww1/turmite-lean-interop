import Short62.Diagnostics
import Short26.LLRRRLRLLRLLLR
import Short26.LLRRRLRLLRLLRRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short26
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRLLRLLLR
def result : Record :=
  record (xs := path) proved .west seg16420 seg16421 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRLLLR

namespace LLRRRLRLLRLLRRR
def result : Record :=
  record (xs := path) proved .west seg21068 seg21069 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRLLRRR

def block6 : List Record := [
  LLRRRLRLLRLLLR.result,
  LLRRRLRLLRLLRRR.result]

end AtlasFrontier.Short26
