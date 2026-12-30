import Short62.Diagnostics
import Short18.LLLLLLLRRLLRRRL
import Short18.LRRLLRLRLRLLL
import Short18.LRLRLRRLLLRLRRLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short18
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLLLLLRRLLRRRL
def result : Record :=
  record (xs := path) proved .east seg163224 seg163225 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLLRRLLRRRL

namespace LRRLLRLRLRLLL
def result : Record :=
  record (xs := path) proved .east seg166792 seg166793 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRLLRLRLRLLL

namespace LRLRLRRLLLRLRRLL
def result : Record :=
  record (xs := path) proved .west seg167092 seg167093 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLLLRLRRLL

def block5 : List Record := [
  LLLLLLLRRLLRRRL.result,
  LRRLLRLRLRLLL.result,
  LRLRLRRLLLRLRRLL.result]

end AtlasFrontier.Short18
