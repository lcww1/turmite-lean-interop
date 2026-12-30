import Short62.Diagnostics
import Short30.LRLRRRRRLLLRRRR
import Short30.LLLRLRRLRLRRLLL
import Short30.LLRRRLRL
import Short30.LLRRLRRRLRLLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short30
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRRRRRLLLRRRR
def result : Record :=
  record (xs := path) proved .south seg77553 seg77554 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRRLLLRRRR

namespace LLLRLRRLRLRRLLL
def result : Record :=
  record (xs := path) proved .east seg67080 seg67081 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLRRLRLRRLLL

namespace LLRRRLRL
def result : Record :=
  record (xs := path) proved .west seg79450 seg79451 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRL

namespace LLRRLRRRLRLLLL
def result : Record :=
  record (xs := path) proved .north seg78933 seg78934 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLRRRLRLLLL

def block6 : List Record := [
  LRLRRRRRLLLRRRR.result,
  LLLRLRRLRLRRLLL.result,
  LLRRRLRL.result,
  LLRRLRRRLRLLLL.result]

end AtlasFrontier.Short30
