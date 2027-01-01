import Short3000.Pilot
import Short3000.Batch4
import Short3000.Batch5
import Short3000.Batch6

namespace AtlasFrontier.Short3000
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block4 ++ block5 ++ block6).map liftRecord
def more := first7 ++ later

theorem roster : unique more ∧ more.length = 13 ∧
    count later = ⟨6,17246094,2246,68,70,3,1,3,4,2⟩ ∧
    (later.map fun r => r.c.delay).sum = 1209 ∧
    (later.all fun r => decide (2750000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 3000000)) = true :=
  by decide +kernel

theorem census : count more = ⟨13,35799143,4654,130,137,8,5,4,6,2⟩ ∧
    more.countP Entry.extra = 2 ∧ (more.map fun r => r.c.delay).sum = 1600 ∧
    (more.map Entry.wrap).sum = 7 ∧ (more.map Entry.pairedCount).sum = 0 ∧
    (more.all fun r => decide (r.c.delay ≤ 813)) = true :=
  by decide +kernel

end AtlasFrontier.Short3000
