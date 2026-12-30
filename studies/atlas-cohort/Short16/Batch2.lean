import Short62.Diagnostics
import Short16.LLRLLLLLRRLRLRRR
import Short16.LLRRLLRRRLLLLRL
import Short16.LLLLLRRLRRRLLLLR
import Short16.LLLLLRRRRRLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short16
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLLLLLRRLRLRRR
def result : Record :=
  record (xs := path) proved .east seg103860 seg103861 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLLLLLRRLRLRRR

namespace LLRRLLRRRLLLLRL
def result : Record :=
  record (xs := path) proved .west seg103670 seg103671 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLLRRRLLLLRL

namespace LLLLLRRLRRRLLLLR
def result : Record :=
  record (xs := path) proved .south seg102915 seg102916 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRRLRRRLLLLR

namespace LLLLLRRRRRLLL
def result : Record :=
  record (xs := path) proved .east seg102114 seg102115 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLRRRRRLLL

def block2 : List Record := [
  LLRLLLLLRRLRLRRR.result,
  LLRRLLRRRLLLLRL.result,
  LLLLLRRLRRRLLLLR.result,
  LLLLLRRRRRLLL.result]

end AtlasFrontier.Short16
