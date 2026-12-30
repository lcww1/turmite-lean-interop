import Short62.Diagnostics
import Short26.LLRLRRLLLLLRRR
import Short26.LLLRRLRLLLRRLLRL
import Short26.LLRRRLRLRLLRRRLR
import Short26.LRLRRRRLLLLLRRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short26
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRRLLLLLRRR
def result : Record :=
  record (xs := path) proved .north seg18077 seg18078 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLLRRR

namespace LLLRRLRLLLRRLLRL
def result : Record :=
  record (xs := path) proved .east seg18156 seg18157 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRLRLLLRRLLRL

namespace LLRRRLRLRLLRRRLR
def result : Record :=
  record (xs := path) proved .north seg15637 seg15638 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRRLRLRLLRRRLR

namespace LRLRRRRLLLLLRRR
def result : Record :=
  record (xs := path) proved .east seg19446 seg19447 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRLLLLLRRR

def block3 : List Record := [
  LLRLRRLLLLLRRR.result,
  LLLRRLRLLLRRLLRL.result,
  LLRRRLRLRLLRRRLR.result,
  LRLRRRRLLLLLRRR.result]

end AtlasFrontier.Short26
