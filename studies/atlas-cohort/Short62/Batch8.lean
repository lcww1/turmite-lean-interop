import Short62.Diagnostics
import Short62.LRLRLRLL
import Short62.LRLRRLRRRLRLLRR
import Short62.LRLRLRLLLRRR
import Short62.LRLRLRLLLLLR
import Short62.LLLLLRRRLLLRR
import Short62.LLLLLLLLLLRLRLLR
import Short62.LLLLLRRRLLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short62
open TurmiteLean LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRLRLL
def result : Record :=
  record (xs := path) proved .south seg4173 seg4174 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLL

namespace LRLRRLRRRLRLLRR
def result : Record :=
  record (xs := path) proved .west seg4140 seg4141 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLRRRLRLLRR

namespace LRLRLRLLLRRR
def result : Record :=
  record (xs := path) proved .west seg4252 seg4253 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLLLRRR

namespace LRLRLRLLLLLR
def result : Record :=
  record (xs := path) proved .west seg4476 seg4477 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLLLLLR

namespace LLLLLRRRLLLRR
def result : Record :=
  record (xs := path) proved .east seg4400 seg4401 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRRRLLLRR

namespace LLLLLLLLLLRLRLLR
def result : Record :=
  record (xs := path) proved .north seg3781 seg3782 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLLLLLRLRLLR

namespace LLLLLRRRLLLL
def result : Record :=
  record (xs := path) proved .south seg4685 seg4686 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRRRLLLL

def block8 : List Record := [
  LRLRLRLL.result,
  LRLRRLRRRLRLLRR.result,
  LRLRLRLLLRRR.result,
  LRLRLRLLLLLR.result,
  LLLLLRRRLLLRR.result,
  LLLLLLLLLLRLRLLR.result,
  LLLLLRRRLLLL.result]

end AtlasFrontier.Short62
