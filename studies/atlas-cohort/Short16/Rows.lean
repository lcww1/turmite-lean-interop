import Short16.Pilot
import Short16.Batch3
import Short16.Batch4
import Short16.Batch5

namespace AtlasFrontier.Short16
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block3 ++ block4 ++ block5).map liftRecord
def more := first7 ++ later

theorem roster : unique more ∧ more.length = 16 ∧
    (more.map fun r => r.c.obs+r.c.lag).sum = 1765553 ∧
    (later.all fun r => decide (105000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 125000)) = true :=
  by decide +kernel

end AtlasFrontier.Short16
