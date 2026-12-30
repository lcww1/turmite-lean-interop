import Short62.Diagnostics
import Short18.LRRLLRLRLRLLLRRR
import Short18.LRLLLRRLRLLRRLR
import Short18.LLRLRLLLRLRRL

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short18
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LRRLLRLRLRLLLRRR
def result : Record :=
  record (xs := path) proved .west seg166214 seg166215 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRRLLRLRLRLLLRRR

namespace LRLLLRRLRLLRRLR
def result : Record :=
  record (xs := path) proved .west seg170324 seg170325 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLLLRRLRLLRRLR

namespace LLRLRLLLRLRRL
def result : Record :=
  record (xs := path) proved .north seg171851 seg171852 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLLRLRRL

def block6 : List Record := [
  LRRLLRLRLRLLLRRR.result,
  LRLLLRRLRLLRRLR.result,
  LLRLRLLLRLRRL.result]

end AtlasFrontier.Short18
