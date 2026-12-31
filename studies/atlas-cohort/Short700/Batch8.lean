import Short62.Diagnostics
import Short700.LLLRRLRLLRRLRRRL
import Short700.LRLRLRLRRRRRRLLR
import Short700.LRRRRRLRRRRLLL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short700
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRRLRLLRRLRRRL
def result : Record :=
  record (xs := path) proved .south seg661693 seg661694 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRLRLLRRLRRRL

namespace LRLRLRLRRRRRRLLR
def result : Record :=
  Short350.Pieces.record evidence .west seg645518 seg645519 rfl
end LRLRLRLRRRRRRLLR

namespace LRRRRRLRRRRLLL
def result : Record :=
  record (xs := path) proved .east seg662240 seg662241 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRRRRLRRRRLLL

def block8 : List Record := [
  LLLRRLRLLRRLRRRL.result,
  LRLRLRLRRRRRRLLR.result,
  LRRRRRLRRRRLLL.result]

end AtlasFrontier.Short700
