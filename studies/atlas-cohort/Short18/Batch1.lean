import Short62.Diagnostics
import Short18.LRLRRRLRRLLRRRR
import Short18.LRLRRRLRRLRLRR
import Short18.LRLRRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short18
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRRRLRRLLRRRR
def result : Record :=
  record (xs := path) proved .east seg126148 seg126149 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRLRRLLRRRR

namespace LRLRRRLRRLRLRR
def result : Record :=
  record (xs := path) proved .north seg128259 seg128260 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRLRRLRLRR

namespace LRLRRLRR
def result : Record :=
  record (xs := path) proved .north seg129217 seg129218 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLRR

def block1 : List Record := [
  LRLRRRLRRLLRRRR.result,
  LRLRRRLRRLRLRR.result,
  LRLRRLRR.result]

end AtlasFrontier.Short18
