import Short62.Diagnostics
import ShortMillion.LLRLRLRRRLLRLLRR
import ShortMillion.LLLLLLRRLRRRRRLL
import ShortMillion.LLRRRLLLLLLRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.ShortMillion
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRLRRRLLRLLRR
def result : Record :=
  Short350.Pieces.record evidence .west seg709848 seg709849 rfl
end LLRLRLRRRLLRLLRR

namespace LLLLLLRRLRRRRRLL
def result : Record :=
  Short350.Pieces.record evidence .south seg712769 seg712770 rfl
end LLLLLLRRLRRRRRLL

namespace LLRRRLLLLLLRLL
def result : Record :=
  record (xs := path) proved .west seg736298 seg736299 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLLLLLRLL

def block1 : List Record := [
  LLRLRLRRRLLRLLRR.result,
  LLLLLLRRLRRRRRLL.result,
  LLRRRLLLLLLRLL.result]

end AtlasFrontier.ShortMillion
