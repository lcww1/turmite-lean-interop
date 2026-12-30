import Short62.Diagnostics
import Short62.LLRRRLRLLRLLLRL
import Short62.LLLLLRLLLLRLRRR
import Short62.LRLRLRRLLLRLRR
import Short62.LLRRRLLLLLRLR
import Short62.LRLRLRLLLRL
import Short62.LLRLRRLLLRRLLL
import Short62.LLRRRLRLLLLRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short62
open TurmiteLean LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLRLLRLLLRL
def result : Record :=
  record (xs := path) proved .south seg2857 seg2858 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLRLLLRL

namespace LLLLLRLLLLRLRRR
def result : Record :=
  record (xs := path) proved .south seg2967 seg2968 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRLLLLRLRRR

namespace LRLRLRRLLLRLRR
def result : Record :=
  record (xs := path) proved .south seg3673 seg3674 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLLLRLRR

namespace LLRRRLLLLLRLR
def result : Record :=
  record (xs := path) proved .south seg4107 seg4108 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLLLLRLR

namespace LRLRLRLLLRL
def result : Record :=
  record (xs := path) proved .east seg4072 seg4073 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLLLRL

namespace LLRLRRLLLRRLLL
def result : Record :=
  record (xs := path) proved .west seg3884 seg3885 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLRRLLL

namespace LLRRRLRLLLLRLRR
def result : Record :=
  record (xs := path) proved .north seg3747 seg3748 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLLLLRLRR

def block7 : List Record := [
  LLRRRLRLLRLLLRL.result,
  LLLLLRLLLLRLRRR.result,
  LRLRLRRLLLRLRR.result,
  LLRRRLLLLLRLR.result,
  LRLRLRLLLRL.result,
  LLRLRRLLLRRLLL.result,
  LLRRRLRLLLLRLRR.result]

end AtlasFrontier.Short62
