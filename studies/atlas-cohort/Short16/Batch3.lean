import Short62.Diagnostics
import Short16.LLLRLRRRLLRLRLLL
import Short16.LRLRRRRLRRLLRL
import Short16.LLRLRRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short16
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLRRRLLRLRLLL
def result : Record :=
  record (xs := path) proved .north seg106907 seg106908 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLRRRLLRLRLLL

namespace LRLRRRRLRRLLRL
def result : Record :=
  record (xs := path) proved .north seg107169 seg107170 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRLRRLLRL

namespace LLRLRRLL
def result : Record :=
  record (xs := path) proved .north seg109817 seg109818 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLL

def block3 : List Record := [
  LLLRLRRRLLRLRLLL.result,
  LRLRRRRLRRLLRL.result,
  LLRLRRLL.result]

end AtlasFrontier.Short16
