import Short1600.Pilot
import Short1600.Batch5
import Short1600.Batch6
import Short1600.Batch7
import Short1600.Batch8

namespace AtlasFrontier.Short1600
open Short16 (liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block5 ++ block6 ++ block7 ++ block8).map liftRecord
def more := first10 ++ later

theorem roster : unique more ∧ more.length = 20 ∧
    count later = ⟨10,15133927,30428,409,414,5,3,2,5,2⟩ ∧
    (later.map fun r => r.c.delay).sum = 2579 ∧
    (later.all fun r => decide (1450000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 1600000)) = true :=
  by decide +kernel

end AtlasFrontier.Short1600
