import Short62.Diagnostics
import Short508.LLLRLLRLRRLRLR
import Short508.LLRRRLLLLRLLR
import Short508.LLLRLLRLLRLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short508
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLLRLRRLRLR
def result : Record :=
  record (xs := path) proved .west seg464518 seg464519 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLRRLRLR

namespace LLRRRLLLLRLLR
def result : Record :=
  record (xs := path) proved .east seg465412 seg465413 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLLLRLLR

namespace LLLRLLRLLRLLL
def result : Record :=
  record (xs := path) proved .west seg473210 seg473211 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLLRLLL

def block6 : List Record := [
  LLLRLLRLRRLRLR.result,
  LLRRRLLLLRLLR.result,
  LLLRLLRLLRLLL.result]

end AtlasFrontier.Short508
