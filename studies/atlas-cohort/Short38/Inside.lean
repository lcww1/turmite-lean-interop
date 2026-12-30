import Short38.Pilot
import Short38.Balance
import Short62

/-! For seven interior predecessors the run count alone leaves the wrap
undetermined. Check just the last constant run against the translated
first hull, using the already certified replay. -/
namespace AtlasFrontier.Short38
open Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

open LLLLRRLRRRL in
theorem seam_LLLLRRLRRRL : Matches result :=
  remaining (xs := path) seg759 (by decide +kernel) (plan.getLast (by decide))
    (by decide +kernel) rfl rfl (by decide +kernel)

open LLRRRLRLLRLLRR in
theorem seam_LLRRRLRLLRLLRR : Matches result :=
  remaining (xs := path) seg818 (by decide +kernel) (plan.getLast (by decide))
    (by decide +kernel) rfl rfl (by decide +kernel)

open LLRRRLRLLRRLRR in
theorem seam_LLRRRLRLLRRLRR : Matches result :=
  remaining (xs := path) seg1755 (by decide +kernel) (plan.getLast (by decide))
    (by decide +kernel) rfl rfl (by decide +kernel)

open LLLRRLRLLLRLRL in
theorem seam_LLLRRLRLLLRLRL : Matches result :=
  remaining (xs := path) seg3121 (by decide +kernel) (plan.getLast (by decide))
    (by decide +kernel) rfl rfl (by decide +kernel)

open LRRLRLRRRLLLL in
theorem seam_LRRLRLRRRLLLL : Matches result :=
  remaining (xs := path) seg5545 (by decide +kernel) (plan.getLast (by decide))
    (by decide +kernel) rfl rfl (by decide +kernel)

open LLRRRLRLLRRLLR in
theorem seam_LLRRRLRLLRRLLR : Matches result :=
  remaining (xs := path) seg6604 (by decide +kernel) (plan.getLast (by decide))
    (by decide +kernel) rfl rfl (by decide +kernel)

open LLLRRRLLLLRRLLRL in
theorem seam_LLLRRRLLLLRRLLRL : Matches result :=
  remaining (xs := path) seg7702 (by decide +kernel) (plan.getLast (by decide))
    (by decide +kernel) rfl rfl (by decide +kernel)

end AtlasFrontier.Short38
