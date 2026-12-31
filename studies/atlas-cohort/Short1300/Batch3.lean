import Short62.Diagnostics
import Short1300.LRLRLRLRRRRRRRLR
import Short1300.LLLRRRLLRRLRRLLR
import Short1300.LRLRRRRLLLRRRLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1300
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRLRLRLRRRRRRRLR
def result : Record :=
  Short350.Pieces.record evidence .north seg1099005 seg1099006 rfl
end LRLRLRLRRRRRRRLR

namespace LLLRRRLLRRLRRLLR
def result : Record :=
  record (xs := path) proved .north seg1136053 seg1136054 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRRRLLRRLRRLLR

namespace LRLRRRRLLLRRRLRL
def result : Record :=
  record (xs := path) proved .west seg1147164 seg1147165 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRRRLLLRRRLRL

def block3 : List Record := [
  LRLRLRLRRRRRRRLR.result,
  LLLRRRLLRRLRRLLR.result,
  LRLRRRRLLLRRRLRL.result]

end AtlasFrontier.Short1300
