import Short30.Batch1
import Short30.Batch2
import Short30.Batch3
import Short62.Census

namespace AtlasFrontier.Short30
open Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first11 := block1 ++ block2 ++ block3

theorem pilot : uniqueWords first11 ∧ first11.length = 11 ∧
    (first11.map fun r => r.c.obs+r.c.lag).sum = 620690 ∧
    (first11.all fun r => decide (50000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 60000)) = true :=
  by decide +kernel

end AtlasFrontier.Short30
