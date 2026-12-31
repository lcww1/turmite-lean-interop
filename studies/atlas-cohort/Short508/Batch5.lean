import Short62.Diagnostics
import Short508.LRLRLRRLLLRRR
import Short508.LLRRRLRRLRRRL
import Short508.LLRLRLRLLLRRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short508
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRLRRLLLRRR
def result : Record :=
  record (xs := path) proved .east seg423902 seg423903 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLLLRRR

namespace LLRRRLRRLRRRL
def result : Record :=
  record (xs := path) proved .south seg438479 seg438480 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRRLRRRL

namespace LLRLRLRLLLRRLRR
def result : Record :=
  record (xs := path) proved .south seg447831 seg447832 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLRLLLRRLRR

def block5 : List Record := [
  LRLRLRRLLLRRR.result,
  LLRRRLRRLRRRL.result,
  LLRLRLRLLLRRLRR.result]

end AtlasFrontier.Short508
