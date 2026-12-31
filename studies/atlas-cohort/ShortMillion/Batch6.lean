import Short62.Diagnostics
import ShortMillion.LLLLRLLRLRRLLRLR
import ShortMillion.LRLRRLRRLRRLRLL
import ShortMillion.LLLRLLLLRLRLRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.ShortMillion
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLRLLRLRRLLRLR
def result : Record :=
  record (xs := path) proved .west seg905000 seg905001 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLRLRRLLRLR

namespace LRLRRLRRLRRLRLL
def result : Record :=
  record (xs := path) proved .west seg905364 seg905365 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLRRLRRLRLL

namespace LLLRLLLLRLRLRLL
def result : Record :=
  Short350.Pieces.record evidence .east seg938562 seg938563 rfl
end LLLRLLLLRLRLRLL

def block6 : List Record := [
  LLLLRLLRLRRLLRLR.result,
  LRLRRLRRLRRLRLL.result,
  LLLRLLLLRLRLRLL.result]

end AtlasFrontier.ShortMillion
