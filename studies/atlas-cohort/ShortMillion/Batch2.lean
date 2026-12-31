import Short62.Diagnostics
import ShortMillion.LLRLRRLRLLLLLRL
import ShortMillion.LLRRRLRLLLLLRRRL
import ShortMillion.LRRRLRRLLLRLRLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.ShortMillion
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRRLRLLLLLRL
def result : Record :=
  Short350.Pieces.record evidence .west seg751308 seg751309 rfl
end LLRLRRLRLLLLLRL

namespace LLRRRLRLLLLLRRRL
def result : Record :=
  record (xs := path) proved .west seg774720 seg774721 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLLLLRRRL

namespace LRRRLRRLLLRLRLLL
def result : Record :=
  record (xs := path) proved .east seg785450 seg785451 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRRLRRLLLRLRLLL

def block2 : List Record := [
  LLRLRRLRLLLLLRL.result,
  LLRRRLRLLLLLRRRL.result,
  LRRRLRRLLLRLRLLL.result]

end AtlasFrontier.ShortMillion
