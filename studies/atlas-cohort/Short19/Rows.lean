import Short19.Pilot
import Short19.Batch4
import Short19.Batch5
import Short19.Batch6

namespace AtlasFrontier.Short19
open Short16 (liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block4 ++ block5 ++ block6).map liftRecord
def more := first10 ++ later

theorem roster : unique more ∧ more.length = 19 ∧
    count later = ⟨9,2050880,4420,112,117,7,5,2,4,0⟩ ∧
    (later.map fun r => r.c.delay).sum = 648 ∧
    (later.all fun r => decide (200000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 250000)) = true :=
  by decide +kernel

end AtlasFrontier.Short19
