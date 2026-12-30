import Short62.Diagnostics
import Short25.LLRLRRLLLLRRRLR
import Short25.LRLRLRRLLLRRLR
import Short25.LLLLLLLRRLLRRLRL
import Short25.LLRRLLRRRLRLLL
import Short25.LLRLRRLLLLRRRR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short25
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLRLRRLLLLRRRLR
def result : Record :=
  record (xs := path) proved .west seg35020 seg35021 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLRRRLR

namespace LRLRLRRLLLRRLR
def result : Record :=
  record (xs := path) proved .west seg35732 seg35733 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLRLRRLLLRRLR

namespace LLLLLLLRRLLRRLRL
def result : Record :=
  record (xs := path) proved .north seg34327 seg34328 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLLLLLRRLLRRLRL

namespace LLRRLLRRRLRLLL
def result : Record :=
  record (xs := path) proved .north seg37443 seg37444 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLLRRRLRLLL

namespace LLRLRRLLLLRRRR
def result : Record :=
  record (xs := path) proved .north seg37897 seg37898 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLLRRRR

def block3 : List Record := [
  LLRLRRLLLLRRRLR.result,
  LRLRLRRLLLRRLR.result,
  LLLLLLLRRLLRRLRL.result,
  LLRRLLRRRLRLLL.result,
  LLRLRRLLLLRRRR.result]

end AtlasFrontier.Short25
