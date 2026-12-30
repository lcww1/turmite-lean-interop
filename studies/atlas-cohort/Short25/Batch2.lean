import Short62.Diagnostics
import Short25.LLRRRLLRLLLLR
import Short25.LLLLLRRRLLLLL
import Short25.LRLRLRRLRRRLRRR
import Short25.LRLRRRLRRLLLRR
import Short25.LLLRLRRLRRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short25
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLLRLLLLR
def result : Record :=
  record (xs := path) proved .west seg29688 seg29689 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLRLLLLR

namespace LLLLLRRRLLLLL
def result : Record :=
  record (xs := path) proved .west seg29940 seg29941 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRRRLLLLL

namespace LRLRLRRLRRRLRRR
def result : Record :=
  record (xs := path) proved .east seg29228 seg29229 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLRRRLRRR

namespace LRLRRRLRRLLLRR
def result : Record :=
  record (xs := path) proved .east seg32242 seg32243 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRLRRLLLRR

namespace LLLRLRRLRRLR
def result : Record :=
  record (xs := path) proved .north seg34463 seg34464 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLRRLRRLR

def block2 : List Record := [
  LLRRRLLRLLLLR.result,
  LLLLLRRRLLLLL.result,
  LRLRLRRLRRRLRRR.result,
  LRLRRRLRRLLLRR.result,
  LLLRLRRLRRLR.result]

end AtlasFrontier.Short25
