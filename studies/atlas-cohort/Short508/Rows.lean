import Short508.Pilot
import Short508.Batch6
import Short508.Batch7
import Short508.Batch8
import Short508.Batch9

namespace AtlasFrontier.Short508
open Short16 (liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def later := (block6 ++ block7 ++ block8 ++ block9).map liftRecord
def more := first15 ++ later

theorem roster : unique more ∧ more.length = 25 ∧
    count later = ⟨10,4862888,13274,234,238,5,3,4,6,0⟩ ∧
    (later.map fun r => r.c.delay).sum = 1957 ∧
    (later.all fun r => decide (450000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 508349)) = true :=
  by decide +kernel

end AtlasFrontier.Short508
