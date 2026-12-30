import Short62.Diagnostics
import Short25.LRLRLRRLLLRRRR
import Short25.LRRRLRLRLLRRLRRL
import Short25.LLRRRLRLRRLLLRL
import Short25.LLLLLRRLLRLLL
import Short25.LRLLRLRRLLLRRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short25
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRLRRLLLRRRR
def result : Record :=
  record (xs := path) proved .south seg25919 seg25920 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLLLRRRR

namespace LRRRLRLRLLRRLRRL
def result : Record :=
  record (xs := path) proved .west seg27558 seg27559 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRRLRLRLLRRLRRL

namespace LLRRRLRLRRLLLRL
def result : Record :=
  record (xs := path) proved .north seg26483 seg26484 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLRRLLLRL

namespace LLLLLRRLLRLLL
def result : Record :=
  record (xs := path) proved .west seg28064 seg28065 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRRLLRLLL

namespace LRLLRLRRLLLRRRL
def result : Record :=
  record (xs := path) proved .west seg28960 seg28961 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLLRLRRLLLRRRL

def block1 : List Record := [
  LRLRLRRLLLRRRR.result,
  LRRRLRLRLLRRLRRL.result,
  LLRRRLRLRRLLLRL.result,
  LLLLLRRLLRLLL.result,
  LRLLRLRRLLLRRRL.result]

end AtlasFrontier.Short25
