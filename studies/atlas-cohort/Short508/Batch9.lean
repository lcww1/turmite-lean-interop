import Short62.Diagnostics
import Short508.LRLRLLLRRLRRRRRL
import Short508.LRLRLRLLRLRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short508
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRLLLRRLRRRRRL
def result : Record :=
  record (xs := path) proved .east seg503910 seg503911 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLLLRRLRRRRRL

namespace LRLRLRLLRLRRL
def result : Record :=
  record (xs := path) proved .east seg507268 seg507269 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLLRLRRL

def block9 : List Record := [
  LRLRLLLRRLRRRRRL.result,
  LRLRLRLLRLRRL.result]

end AtlasFrontier.Short508
