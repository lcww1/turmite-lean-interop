import Short62.Diagnostics
import Short350.LLLLLLLRLRRLLRR
import Short350.LRLRRRRLRLLRRL
import Short350.LLRLRRLLLLRRLLL
import Short350.LRLRLRLRRRRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short350
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLLLLRLRRLLRR
def result : Record :=
  record (xs := path) proved .north seg290617 seg290618 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLLRLRRLLRR

namespace LRLRRRRLRLLRRL
def result : Record :=
  record (xs := path) proved .south seg293149 seg293150 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRLRLLRRL

namespace LLRLRRLLLLRRLLL
def result : Record :=
  record (xs := path) proved .west seg296030 seg296031 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLRRLLL

namespace LRLRLRLRRRRRL
def result : Record :=
  record (xs := path) proved .east seg293708 seg293709 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLRRRRRL

def block4 : List Record := [
  LLLLLLLRLRRLLRR.result,
  LRLRRRRLRLLRRL.result,
  LLRLRRLLLLRRLLL.result,
  LRLRLRLRRRRRL.result]

end AtlasFrontier.Short350
