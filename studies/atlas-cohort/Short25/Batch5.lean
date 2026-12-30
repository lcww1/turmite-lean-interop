import Short62.Diagnostics
import Short25.LLLRLLRLRLRRRL
import Short25.LLRLRLLRRLLLRR
import Short25.LRLLRLRRLLLRRLL
import Short25.LLRRLLLRRLRLLR
import Short25.LLRLRRLLLRRLR

/-! Additional diagnostics linked to the checked snapshots. -/
namespace AtlasFrontier.Short25
open TurmiteLean LastFailure AtlasFrontier.Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace LLLRLLRLRLRRRL
def result : Record :=
  record (xs := path) proved .west seg45740 seg45741 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLLRLLRLRLRRRL

namespace LLRLRLLRRLLLRR
def result : Record :=
  record (xs := path) proved .east seg46510 seg46511 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRLLRRLLLRR

namespace LRLLRLRRLLLRRLL
def result : Record :=
  record (xs := path) proved .north seg47073 seg47074 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LRLLRLRRLLLRRLL

namespace LLRRLLLRRLRLLR
def result : Record :=
  record (xs := path) proved .north seg47303 seg47304 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRRLLLRRLRLLR

namespace LLRLRRLLLRRLR
def result : Record :=
  record (xs := path) proved .east seg48354 seg48355 rfl
    (by decide +kernel) (plan.head (by decide)) (by decide +kernel) rfl
end LLRLRRLLLRRLR

def block5 : List Record := [
  LLLRLLRLRLRRRL.result,
  LLRLRLLRRLLLRR.result,
  LRLLRLRRLLLRRLL.result,
  LLRRLLLRRLRLLR.result,
  LLRLRRLLLRRLR.result]

end AtlasFrontier.Short25
