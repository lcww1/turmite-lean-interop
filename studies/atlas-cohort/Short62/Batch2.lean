import Short62.Diagnostics
import Short62.LLRRRLRLLRRLLLR
import Short62.LRLRRRRRLRRRR
import Short62.LLLLRLRLRLLRRLRL
import Short62.LLLRLLRLLRRLRRL
import Short62.LLRRRLL
import Short62.LLLRRRLLRLLRLLRR
import Short62.LLRRRLRLLRLLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short62
open TurmiteLean LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRLLRRLLLR
def result : Record :=
  record (xs := path) proved .north seg541 seg542 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRRLLLR

namespace LRLRRRRRLRRRR
def result : Record :=
  record (xs := path) proved .east seg868 seg869 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRRLRRRR

namespace LLLLRLRLRLLRRLRL
def result : Record :=
  record (xs := path) proved .east seg792 seg793 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLRLRLLRRLRL

namespace LLLRLLRLLRRLRRL
def result : Record :=
  record (xs := path) proved .west seg938 seg939 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLLRRLRRL

namespace LLRRRLL
def result : Record :=
  record (xs := path) proved .east seg976 seg977 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLL

namespace LLLRRRLLRLLRLLRR
def result : Record :=
  record (xs := path) proved .east seg716 seg717 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLLRLLRLLRR

namespace LLRRRLRLLRLLRR
def result : Record :=
  record (xs := path) proved .north seg817 seg818 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRLLRR

def block2 : List Record := [
  LLRRRLRLLRRLLLR.result,
  LRLRRRRRLRRRR.result,
  LLLLRLRLRLLRRLRL.result,
  LLLRLLRLLRRLRRL.result,
  LLRRRLL.result,
  LLLRRRLLRLLRLLRR.result,
  LLRRRLRLLRLLRR.result]

end AtlasFrontier.Short62
