import Short62.Diagnostics
import Short1300.LRLLLLRLLRLRR
import Short1300.LLRRLRLLLLLRRRLL
import Short1300.LRLRRLLLRRLRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1300
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLLLLRLLRLRR
def result : Record :=
  record (xs := path) proved .east seg1001660 seg1001661 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLLLLRLLRLRR

namespace LLRRLRLLLLLRRRLL
def result : Record :=
  record (xs := path) proved .east seg1011998 seg1011999 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLRLLLLLRRRLL

namespace LRLRRLLLRRLRLRR
def result : Record :=
  record (xs := path) proved .north seg1072285 seg1072286 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLLLRRLRLRR

def block1 : List Record := [
  LRLLLLRLLRLRR.result,
  LLRRLRLLLLLRRRLL.result,
  LRLRRLLLRRLRLRR.result]

end AtlasFrontier.Short1300
