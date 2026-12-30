import Short62.Diagnostics
import Short26.LRLRRLRLRLRRLLLL
import Short26.LRLLRLRRLLLRRR
import Short26.LRLLRLRRLLRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short26
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRRLRLRLRRLLLL
def result : Record :=
  record (xs := path) proved .south seg23963 seg23964 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLRLRLRRLLLL

namespace LRLLRLRRLLLRRR
def result : Record :=
  record (xs := path) proved .south seg24305 seg24306 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLLRLRRLLLRRR

namespace LRLLRLRRLLRRL
def result : Record :=
  record (xs := path) proved .west seg24524 seg24525 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLLRLRRLLRRL

def block7 : List Record := [
  LRLRRLRLRLRRLLLL.result,
  LRLLRLRRLLLRRR.result,
  LRLLRLRRLLRRL.result]

end AtlasFrontier.Short26
