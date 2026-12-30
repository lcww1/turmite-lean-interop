import Short25.Pilot
import Short25.Batch3
import Short25.Batch4
import Short25.Batch5

namespace AtlasFrontier.Short25
open Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := block3 ++ block4 ++ block5
def more := first10 ++ later

theorem roster : uniqueWords more ∧ more.length = 25 ∧
    (more.map fun r => r.c.obs+r.c.lag).sum = 924623 ∧
    (later.all fun r => decide (35000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 50000)) = true :=
  by decide +kernel

end AtlasFrontier.Short25
