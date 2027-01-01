import Short2000.Pilot
import Short2000.Batch4
import Short2000.Batch5
import Short2000.Batch6
import Short2000.Batch7

namespace AtlasFrontier.Short2000
open Short16 (liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block4 ++ block5 ++ block6 ++ block7).map liftRecord
def more := first7 ++ later

theorem roster : unique more ∧ more.length = 17 ∧
    count later = ⟨10,18822615,6470,160,166,6,3,3,4,1⟩ ∧
    (later.map fun r => r.c.delay).sum = 3646 ∧
    (later.all fun r => decide (1800000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 2000000)) = true :=
  by decide +kernel

end AtlasFrontier.Short2000
