import Short62.Diagnostics
import Short508.LRLRRLRRRLRRR
import Short508.LRLRLRRLLRRLRRLL
import Short508.LRLRLRLRRLLRRRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short508
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRRLRRRLRRR
def result : Record :=
  record (xs := path) proved .west seg366684 seg366685 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLRRRLRRR

namespace LRLRLRRLLRRLRRLL
def result : Record :=
  record (xs := path) proved .north seg367489 seg367490 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLLRRLRRLL

namespace LRLRLRLRRLLRRRLL
def result : Record :=
  record (xs := path) proved .north seg367575 seg367576 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLRRLLRRRLL

def block2 : List Record := [
  LRLRRLRRRLRRR.result,
  LRLRLRRLLRRLRRLL.result,
  LRLRLRLRRLLRRRLL.result]

end AtlasFrontier.Short508
