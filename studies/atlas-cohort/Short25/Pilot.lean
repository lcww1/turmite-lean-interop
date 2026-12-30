import Short25.Batch1
import Short25.Batch2
import Short62.Census

namespace AtlasFrontier.Short25
open Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first10 := block1 ++ block2

theorem pilot : uniqueWords first10 ∧ first10.length = 10 ∧
    (first10.map fun r => r.c.obs+r.c.lag).sum = 299261 ∧
    (first10.all fun r => decide (25000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 35000)) = true :=
  by decide +kernel

end AtlasFrontier.Short25
