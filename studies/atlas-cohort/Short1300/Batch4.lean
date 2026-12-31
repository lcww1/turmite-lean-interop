import Short62.Diagnostics
import Short1300.LLLRRRLLLLRRLR
import Short1300.LLRLLLRLLLRLLLLL
import Short1300.LRLRLRRRLRRLRRRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1300
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRRRLLLLRRLR
def result : Record :=
  record (xs := path) proved .west seg1157006 seg1157007 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLLLLRRLR

namespace LLRLLLRLLLRLLLLL
def result : Record :=
  record (xs := path) proved .west seg1161844 seg1161845 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLLLRLLLRLLLLL

namespace LRLRLRRRLRRLRRRR
def result : Record :=
  record (xs := path) proved .east seg1182054 seg1182055 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRRLRRLRRRR

def block4 : List Record := [
  LLLRRRLLLLRRLR.result,
  LLRLLLRLLLRLLLLL.result,
  LRLRLRRRLRRLRRRR.result]

end AtlasFrontier.Short1300
