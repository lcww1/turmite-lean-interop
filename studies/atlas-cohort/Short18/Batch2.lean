import Short62.Diagnostics
import Short18.LLLRLLRLRRRLLLL
import Short18.LLRRRLLLLRLLL
import Short18.LLRLLLRRLLLRLRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short18
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLLRLRRRLLLL
def result : Record :=
  record (xs := path) proved .north seg128337 seg128338 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLRRRLLLL

namespace LLRRRLLLLRLLL
def result : Record :=
  record (xs := path) proved .north seg135917 seg135918 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLLLRLLL

namespace LLRLLLRRLLLRLRRL
def result : Record :=
  record (xs := path) proved .west seg141562 seg141563 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLLLRRLLLRLRRL

def block2 : List Record := [
  LLLRLLRLRRRLLLL.result,
  LLRRRLLLLRLLL.result,
  LLRLLLRRLLLRLRRL.result]

end AtlasFrontier.Short18
