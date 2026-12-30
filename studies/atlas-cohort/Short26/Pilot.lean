import Short26.Batch1
import Short26.Batch2
import Short26.Batch3
import Short62.Census

namespace AtlasFrontier.Short26
open Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first14 := block1 ++ block2 ++ block3

theorem pilot : uniqueWords first14 ∧ first14.length = 14 ∧
    (first14.map fun r => r.c.obs+r.c.lag).sum = 244359 ∧
    (first14.all fun r => decide (15000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 20000)) = true :=
  by decide +kernel

end AtlasFrontier.Short26
