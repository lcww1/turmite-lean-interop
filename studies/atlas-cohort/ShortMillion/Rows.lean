import ShortMillion.Pilot
import ShortMillion.Batch6
import ShortMillion.Batch7
import ShortMillion.Batch4
import ShortMillion.Batch5

namespace AtlasFrontier.ShortMillion
open Short16 (liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block4 ++ block5 ++ block6 ++ block7).map liftRecord
def more := first9 ++ later

theorem roster : unique more ∧ more.length = 20 ∧
    count later = ⟨11,9841166,14310,235,239,10,1,9,7,1⟩ ∧
    (later.map fun r => r.c.delay).sum = 9757 ∧
    (later.all fun r => decide (800000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 1000000)) = true :=
  by decide +kernel

end AtlasFrontier.ShortMillion
