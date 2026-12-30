import Short62.Diagnostics
import Short25.LLRLRLRRLLRRLLLL
import Short25.LLRRRLRLLRLLRLRL
import Short25.LLLLRLLLRLLLL
import Short25.LLRLRRLLLRRRL
import Short25.LLRRRLLLLLRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short25
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLRRLLRRLLLL
def result : Record :=
  record (xs := path) proved .west seg38332 seg38333 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLRRLLRRLLLL

namespace LLRRRLRLLRLLRLRL
def result : Record :=
  record (xs := path) proved .east seg37812 seg37813 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRLLRLRL

namespace LLLLRLLLRLLLL
def result : Record :=
  record (xs := path) proved .north seg41025 seg41026 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLLRLLLL

namespace LLRLRRLLLRRRL
def result : Record :=
  record (xs := path) proved .north seg41419 seg41420 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLRRRL

namespace LLRRRLLLLLRLRR
def result : Record :=
  record (xs := path) proved .west seg41178 seg41179 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLLLLRLRR

def block4 : List Record := [
  LLRLRLRRLLRRLLLL.result,
  LLRRRLRLLRLLRLRL.result,
  LLLLRLLLRLLLL.result,
  LLRLRRLLLRRRL.result,
  LLRRRLLLLLRLRR.result]

end AtlasFrontier.Short25
