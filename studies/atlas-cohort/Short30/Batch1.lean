import Short62.Diagnostics
import Short30.LRLRLRLRRRRRR
import Short30.LLLRLLRRRLRRL
import Short30.LLRRLRLRLLLRRLLL
import Short30.LLRRLRLRRLLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short30
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRLRLRRRRRR
def result : Record :=
  record (xs := path) proved .east seg47236 seg47237 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRLRRRRRR

namespace LLLRLLRRRLRRL
def result : Record :=
  record (xs := path) proved .east seg52292 seg52293 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRRRLRRL

namespace LLRRLRLRLLLRRLLL
def result : Record :=
  record (xs := path) proved .south seg49859 seg49860 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLRLRLLLRRLLL

namespace LLRRLRLRRLLR
def result : Record :=
  record (xs := path) proved .west seg54888 seg54889 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLRLRRLLR

def block1 : List Record := [
  LRLRLRLRRRRRR.result,
  LLLRLLRRRLRRL.result,
  LLRRLRLRLLLRRLLL.result,
  LLRRLRLRRLLR.result]

end AtlasFrontier.Short30
