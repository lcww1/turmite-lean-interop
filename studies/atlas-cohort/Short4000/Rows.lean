import Short4000.Pilot
import Short4000.Batch4
import Short4000.Batch5
import Short4000.Batch6

namespace AtlasFrontier.Short4000
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block4 ++ block5 ++ block6).map liftRecord
def more := first3 ++ later

theorem roster : unique more ∧ more.length = 8 ∧
    count later = ⟨5,19182378,3170,85,89,1,0,1,3,0⟩ ∧
    (later.map fun r => r.c.delay).sum = 189 ∧
    (later.all fun r => decide (3750000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 4000000)) = true :=
  by decide +kernel

theorem census : count more = ⟨8,29937438,6350,151,156,3,0,3,5,0⟩ ∧
    more.countP Entry.extra = 2 ∧ (more.map fun r => r.c.delay).sum = 412 ∧
    (more.map Entry.wrap).sum = 2 ∧ (more.map Entry.pairedCount).sum = 3 ∧
    (more.all fun r => decide (1 ≤ r.c.delay ∧ r.c.delay ≤ 220)) = true ∧
    ((more.filter fun r => r.c.delay == 1).map fun r => r.c.lag) = [148,806,916,228] :=
  by decide +kernel

end AtlasFrontier.Short4000
