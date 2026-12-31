import Short62.Diagnostics
import ShortMillion.LLLLLLRRLLLRLLRR
import ShortMillion.LRLRLLLRLLLRRRL
import ShortMillion.LRLRLRRRLLRLRLRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.ShortMillion
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLLLRRLLLRLLRR
def result : Record :=
  Short350.Pieces.record evidence .west seg858164 seg858165 rfl
end LLLLLLRRLLLRLLRR

namespace LRLRLLLRLLLRRRL
def result : Record :=
  record (xs := path) proved .north seg887303 seg887304 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLLLRLLLRRRL

namespace LRLRLRRRLLRLRLRR
def result : Record :=
  record (xs := path) proved .east seg900560 seg900561 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRRLLRLRLRR

def block5 : List Record := [
  LLLLLLRRLLLRLLRR.result,
  LRLRLLLRLLLRRRL.result,
  LRLRLRRRLLRLRLRR.result]

end AtlasFrontier.ShortMillion
