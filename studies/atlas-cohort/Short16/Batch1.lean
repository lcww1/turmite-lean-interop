import Short62.Diagnostics
import Short16.LRRLRLRLLLRRRRR
import Short16.LLRRRLLRLLLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short16
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRRLRLRLLLRRRRR
def result : Record :=
  record (xs := path) proved .west seg100026 seg100027 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRLRLRLLLRRRRR

namespace LLRRRLLRLLLRL
def result : Record :=
  record (xs := path) proved .east seg101426 seg101427 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLLRLLLRL

def block1 : List Record := [
  LRRLRLRLLLRRRRR.result,
  LLRRRLLRLLLRL.result]

end AtlasFrontier.Short16
