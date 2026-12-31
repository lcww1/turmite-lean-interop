import Short62.Diagnostics
import Short508.LLLLRLLLLLRRLR
import Short508.LLRLRRLLLLLRLL
import Short508.LLRRLLLRLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short508
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLRLLLLLRRLR
def result : Record :=
  record (xs := path) proved .west seg401796 seg401797 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLRLLLLLRRLR

namespace LLRLRRLLLLLRLL
def result : Record :=
  record (xs := path) proved .north seg405177 seg405178 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLLRLL

namespace LLRRLLLRLLL
def result : Record :=
  record (xs := path) proved .north seg407401 seg407402 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLLLRLLL

def block4 : List Record := [
  LLLLRLLLLLRRLR.result,
  LLRLRRLLLLLRLL.result,
  LLRRLLLRLLL.result]

end AtlasFrontier.Short508
