import Short1600.Batch4
import Short1600.Batch1
import Short1600.Batch4
import Short1600.Batch2
import Short1600.Batch4
import Short1600.Batch3
import Short1600.Batch4
import Short16.Entry

/-! First ten paths in the new replay range, in roster order. -/
namespace AtlasFrontier.Short1600
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first10 := (block1 ++ block2 ++ block3 ++ block4).map liftRecord

theorem pilot : unique first10 ∧
    count first10 = ⟨10,13606262,13172,204,210,7,2,5,4,1⟩ ∧
    (first10.map fun r => r.c.delay).sum = 6086 ∧
    (first10.all fun r => decide (1300000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 1450000)) = true :=
  by decide +kernel

end AtlasFrontier.Short1600
