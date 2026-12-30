import Short62.Diagnostics
import Short16.LRLRLRRLRRRRR
import Short16.LLRRLRLRRLLL
import Short16.LLLRRLRLLLRRLLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short16
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRLRRLRRRRR
def result : Record :=
  record (xs := path) proved .south seg120469 seg120470 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLRRRRR

namespace LLRRLRLRRLLL
def result : Record :=
  record (xs := path) proved .north seg122447 seg122448 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLRLRRLLL

namespace LLLRRLRLLLRRLLR
def result : Record :=
  record (xs := path) proved .west seg123838 seg123839 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRLRLLLRRLLR

def block5 : List Record := [
  LRLRLRRLRRRRR.result,
  LLRRLRLRRLLL.result,
  LLLRRLRLLLRRLLR.result]

end AtlasFrontier.Short16
