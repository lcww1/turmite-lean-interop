import Short62.Diagnostics
import Short1600.LLRLRRLLLLRLLR
import Short1600.LLLLRLLRLLLRRLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1600
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRRLLLLRLLR
def result : Record :=
  record (xs := path) proved .south seg1409527 seg1409528 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLRLLR

namespace LLLLRLLRLLLRRLRL
def result : Record :=
  record (xs := path) proved .north seg1431319 seg1431320 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLRLLLRRLRL

def block4 : List Record := [
  LLRLRRLLLLRLLR.result,
  LLLLRLLRLLLRRLRL.result]

end AtlasFrontier.Short1600
