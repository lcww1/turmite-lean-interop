import Short62.Diagnostics
import Short1300.LLLLRRLRRLR
import Short1300.LLLLLRRRRRRRLL
import Short1300.LLRLRRLLLRLLLLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1300
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLRRLRRLR
def result : Record :=
  record (xs := path) proved .north seg1189231 seg1189232 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRRLRRLR

namespace LLLLLRRRRRRRLL
def result : Record :=
  Short350.Pieces.record evidence .north seg1174837 seg1174838 rfl
end LLLLLRRRRRRRLL

namespace LLRLRRLLLRLLLLRR
def result : Record :=
  record (xs := path) proved .south seg1227483 seg1227484 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLRLLLLRR

def block5 : List Record := [
  LLLLRRLRRLR.result,
  LLLLLRRRRRRRLL.result,
  LLRLRRLLLRLLLLRR.result]

end AtlasFrontier.Short1300
