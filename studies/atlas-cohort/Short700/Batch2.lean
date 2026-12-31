import Short62.Diagnostics
import Short700.LLRRRLLLLLRRR
import Short700.LLLLLLLRRRRRRRL
import Short700.LRLRRRRLRRRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short700
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLLLLLRRR
def result : Record :=
  record (xs := path) proved .east seg534312 seg534313 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLLLLRRR

namespace LLLLLLLRRRRRRRL
def result : Record :=
  Short350.Pieces.record evidence .west seg529260 seg529261 rfl
end LLLLLLLRRRRRRRL

namespace LRLRRRRLRRRLRR
def result : Record :=
  record (xs := path) proved .west seg558372 seg558373 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRLRRRLRR

def block2 : List Record := [
  LLRRRLLLLLRRR.result,
  LLLLLLLRRRRRRRL.result,
  LRLRRRRLRRRLRR.result]

end AtlasFrontier.Short700
