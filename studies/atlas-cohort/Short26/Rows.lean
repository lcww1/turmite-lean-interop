import Short26.Pilot
import Short26.Batch4
import Short26.Batch5
import Short26.Batch6
import Short26.Batch7

namespace AtlasFrontier.Short26
open Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := block4 ++ block5 ++ block6 ++ block7
def more := first14 ++ later

theorem roster : uniqueWords more ∧ more.length = 26 ∧
    (more.map fun r => r.c.obs+r.c.lag).sum = 512590 ∧
    (later.all fun r => decide (20000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 25000)) = true :=
  by decide +kernel

end AtlasFrontier.Short26
