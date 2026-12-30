import Short62.Diagnostics
import Short38.LRLRRRRLRRRLLL
import Short38.LLRLRRLLLLLLR
import Short38.LLLRLLRLRRRLLLLL
import Short38.LLRRLRLRLLLRRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short38
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRRRRLRRRLLL
def result : Record :=
  record (xs := path) proved .east seg14100 seg14101 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRLRRRLLL

namespace LLRLRRLLLLLLR
def result : Record :=
  record (xs := path) proved .north seg14325 seg14326 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLLLR

namespace LLLRLLRLRRRLLLLL
def result : Record :=
  record (xs := path) proved .east seg9830 seg9831 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLRRRLLLLL

namespace LLRRLRLRLLLRRLL
def result : Record :=
  record (xs := path) proved .south seg10799 seg10800 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLRLRLLLRRLL

def block7 : List Record := [
  LRLRRRRLRRRLLL.result,
  LLRLRRLLLLLLR.result,
  LLLRLLRLRRRLLLLL.result,
  LLRRLRLRLLLRRLL.result]

end AtlasFrontier.Short38
