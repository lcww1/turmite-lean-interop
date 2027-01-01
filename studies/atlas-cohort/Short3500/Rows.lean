import Short3500.Pilot
import Short3500.Batch3
import Short3500.Batch4
import Short3500.Batch5

namespace AtlasFrontier.Short3500
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block3 ++ block4 ++ block5).map liftRecord
def more := first4 ++ later

theorem roster : unique more ∧ more.length = 7 ∧
    count later = ⟨3,9866781,2512,42,43,1,1,0,2,1⟩ ∧
    (later.map fun r => r.c.delay).sum = 2055 ∧
    (later.all fun r => decide (3250000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 3500000)) = true :=
  by decide +kernel

theorem census : count more = ⟨7,22478263,5368,104,107,4,2,2,4,1⟩ ∧
    more.countP Entry.extra = 1 ∧ (more.map fun r => r.c.delay).sum = 2923 ∧
    (more.map Entry.wrap).sum = 3 ∧ (more.map Entry.pairedCount).sum = 0 ∧
    (more.all fun r => decide (r.c.delay ≤ 1327)) = true :=
  by decide +kernel

end AtlasFrontier.Short3500
