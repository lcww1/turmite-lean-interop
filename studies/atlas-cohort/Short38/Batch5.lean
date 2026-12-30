import Short62.Diagnostics
import Short38.LLRLLLLLLRRRLLL
import Short38.LLRRRLRLLRLLRLLR
import Short38.LLLRRRLLRLRRR
import Short38.LRLRLRRLRLRLL
import Short38.LLLLRLLRRRLLRLR
import Short38.LLRLRLLRRLLLLRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short38
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLLLLLLRRRLLL
def result : Record :=
  record (xs := path) proved .west seg10558 seg10559 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLLLLLLRRRLLL

namespace LLRRRLRLLRLLRLLR
def result : Record :=
  record (xs := path) proved .east seg9714 seg9715 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRLLRLLR

namespace LLLRRRLLRLRRR
def result : Record :=
  record (xs := path) proved .east seg10688 seg10689 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLLRLRRR

namespace LRLRLRRLRLRLL
def result : Record :=
  record (xs := path) proved .west seg11728 seg11729 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLRLRLL

namespace LLLLRLLRRRLLRLR
def result : Record :=
  record (xs := path) proved .south seg11743 seg11744 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLRRRLLRLR

namespace LLRLRLLRRLLLLRRL
def result : Record :=
  record (xs := path) proved .south seg11689 seg11690 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLRRLLLLRRL

def block5 : List Record := [
  LLRLLLLLLRRRLLL.result,
  LLRRRLRLLRLLRLLR.result,
  LLLRRRLLRLRRR.result,
  LRLRLRRLRLRLL.result,
  LLLLRLLRRRLLRLR.result,
  LLRLRLLRRLLLLRRL.result]

end AtlasFrontier.Short38
