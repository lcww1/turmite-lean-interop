import Short1300.Pilot
import Short1300.Batch4
import Short1300.Batch5
import Short1300.Batch6

namespace AtlasFrontier.Short1300
open Short16 (liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block4 ++ block5 ++ block6).map liftRecord
def more := first9 ++ later

theorem roster : unique more ∧ more.length = 17 ∧
    count later = ⟨8,9647811,39046,388,392,7,2,5,4,0⟩ ∧
    (later.map fun r => r.c.delay).sum = 6294 ∧
    (later.all fun r => decide (1150000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 1300000)) = true :=
  by decide +kernel

end AtlasFrontier.Short1300
