import Short62.Diagnostics
import Short2000.LLLLRLLLRLRLR
import Short2000.LRRRLRLRLLLLRR
import Short2000.LLRRLRLRLRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short2000
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLRLLLRLRLR
def result : Record :=
  Short350.Pieces.record evidence .south seg1821515 seg1821516 rfl
end LLLLRLLLRLRLR

namespace LRRRLRLRLLLLRR
def result : Record :=
  Short350.Pieces.record evidence .south seg1836031 seg1836032 rfl
end LRRRLRLRLLLLRR

namespace LLRRLRLRLRLR
def result : Record :=
  record (xs := path) proved .north seg1840505 seg1840506 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLRLRLRLR

def block4 : List Record := [
  LLLLRLLLRLRLR.result,
  LRRRLRLRLLLLRR.result,
  LLRRLRLRLRLR.result]

end AtlasFrontier.Short2000
