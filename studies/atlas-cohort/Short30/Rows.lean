import Short30.Pilot
import Short30.Batch4
import Short30.Batch5
import Short30.Batch6
import Short30.Batch7
import Short30.Batch8

namespace AtlasFrontier.Short30
open Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := block4 ++ block5 ++ block6 ++ block7 ++ block8
def more := first11 ++ later

theorem roster : uniqueWords more ∧ more.length = 30 ∧
    (more.map fun r => r.c.obs+r.c.lag).sum = 2096447 ∧
    (later.all fun r => decide (60000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 100000)) = true :=
  by decide +kernel

end AtlasFrontier.Short30
