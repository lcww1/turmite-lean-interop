import Short350.Pilot
import Short350.Batch5
import Short350.Batch6
import Short350.Batch7
import Short350.Batch8
import Short350.Batch9

namespace AtlasFrontier.Short350
open Short16 (liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block5 ++ block6 ++ block7 ++ block8 ++ block9).map liftRecord
def more := first13 ++ later

theorem roster : unique more ∧ more.length = 26 ∧
    count later = ⟨13,4177734,65424,347,353,10,5,5,7,0⟩ ∧
    (later.map fun r => r.c.delay).sum = 4144 ∧
    (later.all fun r => decide (300000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 350000)) = true :=
  by decide +kernel

end AtlasFrontier.Short350
