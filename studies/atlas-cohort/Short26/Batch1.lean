import Short62.Diagnostics
import Short26.LLRRRLLLLLRRL
import Short26.LRLRLRRLRRRLL
import Short26.LRLRRRLRRLRRRRRL
import Short26.LLLRRRLRRRLLLL
import Short26.LLLLLRLLLRRRLLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short26
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLLLLLRRL
def result : Record :=
  record (xs := path) proved .west seg14714 seg14715 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLLLLRRL

namespace LRLRLRRLRRRLL
def result : Record :=
  record (xs := path) proved .west seg15018 seg15019 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLRRRLL

namespace LRLRRRLRRLRRRRRL
def result : Record :=
  record (xs := path) proved .north seg16037 seg16038 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRLRRLRRRRRL

namespace LLLRRRLRRRLLLL
def result : Record :=
  record (xs := path) proved .north seg16005 seg16006 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLRRRLLLL

namespace LLLLLRLLLRRRLLR
def result : Record :=
  record (xs := path) proved .east seg16556 seg16557 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRLLLRRRLLR

def block1 : List Record := [
  LLRRRLLLLLRRL.result,
  LRLRLRRLRRRLL.result,
  LRLRRRLRRLRRRRRL.result,
  LLLRRRLRRRLLLL.result,
  LLLLLRLLLRRRLLR.result]

end AtlasFrontier.Short26
