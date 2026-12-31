import Short62.Diagnostics
import Short1300.LLLRRRLLRRRLRRR
import Short1300.LRLRRLRRLLRLLRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short1300
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRRRLLRRRLRRR
def result : Record :=
  Short350.Pieces.record evidence .west seg1241444 seg1241445 rfl
end LLLRRRLLRRRLRRR

namespace LRLRRLRRLLRLLRL
def result : Record :=
  record (xs := path) proved .west seg1274858 seg1274859 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRRLRRLLRLLRL

def block6 : List Record := [
  LLLRRRLLRRRLRRR.result,
  LRLRRLRRLLRLLRL.result]

end AtlasFrontier.Short1300
