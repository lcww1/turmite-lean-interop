import Short62.Diagnostics
import Short62.LLRRRLRLRLRLLLRL
import Short62.LLLLRLRRLLLRRLR
import Short62.LRLRLRLLLLRL
import Short62.LLLLLRLRLRL
import Short62.LLRLLLRR
import Short62.LRLRLRRLLRRRRLRL
import Short62.LLLRRLRLLLRLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short62
open TurmiteLean LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRLRLRLLLRL
def result : Record :=
  record (xs := path) proved .north seg1955 seg1956 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLRLRLLLRL

namespace LLLLRLRRLLLRRLR
def result : Record :=
  record (xs := path) proved .north seg2703 seg2704 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLRRLLLRRLR

namespace LRLRLRLLLLRL
def result : Record :=
  record (xs := path) proved .north seg2871 seg2872 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLLLLRL

namespace LLLLLRLRLRL
def result : Record :=
  record (xs := path) proved .south seg2771 seg2772 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRLRLRL

namespace LLRLLLRR
def result : Record :=
  record (xs := path) proved .south seg2833 seg2834 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLLLRR

namespace LRLRLRRLLRRRRLRL
def result : Record :=
  record (xs := path) proved .north seg1719 seg1720 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLLRRRRLRL

namespace LLLRRLRLLLRLRL
def result : Record :=
  record (xs := path) proved .east seg3120 seg3121 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRLRLLLRLRL

def block6 : List Record := [
  LLRRRLRLRLRLLLRL.result,
  LLLLRLRRLLLRRLR.result,
  LRLRLRLLLLRL.result,
  LLLLLRLRLRL.result,
  LLRLLLRR.result,
  LRLRLRRLLRRRRLRL.result,
  LLLRRLRLLLRLRL.result]

end AtlasFrontier.Short62
