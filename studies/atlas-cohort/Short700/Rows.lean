import Short700.Pilot
import Short700.Batch6
import Short700.Batch7
import Short700.Batch8

namespace AtlasFrontier.Short700
open Short16 (liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block6 ++ block7 ++ block8).map liftRecord
def more := first13 ++ later

theorem roster : unique more ∧ more.length = 22 ∧
    count later = ⟨9,5777979,35320,426,429,5,0,5,6,0⟩ ∧
    (later.map fun r => r.c.delay).sum = 11105 ∧
    (later.all fun r => decide (600000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 700000)) = true :=
  by decide +kernel

end AtlasFrontier.Short700
