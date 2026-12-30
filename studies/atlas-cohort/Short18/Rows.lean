import Short18.Pilot
import Short18.Batch4
import Short18.Batch5
import Short18.Batch6

namespace AtlasFrontier.Short18
open Short16 (liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block4 ++ block5 ++ block6).map liftRecord
def more := first9 ++ later

theorem roster : unique more ∧ more.length = 18 ∧
    count later = ⟨9,1490104,6108,121,125,4,2,2,5,0⟩ ∧
    (later.map fun r => r.c.delay).sum = 1084 ∧
    (later.all fun r => decide (150000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 175000)) = true :=
  by decide +kernel

end AtlasFrontier.Short18
