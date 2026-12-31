import Short62.Diagnostics
import ShortMillion.LLRRRLLRLLLLRRRR
import ShortMillion.LLLLLRRLLRRLRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.ShortMillion
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRRRLLRLLLLRRRR
def result : Record :=
  record (xs := path) proved .north seg957543 seg957544 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLRLLLLRRRR

namespace LLLLLRRLLRRLRLL
def result : Record :=
  record (xs := path) proved .south seg997419 seg997420 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRRLLRRLRLL

def block7 : List Record := [
  LLRRRLLRLLLLRRRR.result,
  LLLLLRRLLRRLRLL.result]

end AtlasFrontier.ShortMillion
