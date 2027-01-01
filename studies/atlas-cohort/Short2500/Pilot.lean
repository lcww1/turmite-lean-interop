import Short2500.Batch1
import Short2500.Batch2
import Short2500.Batch3
import Short16.Entry

/-! First seven paths in the new replay range, in roster order. -/
namespace AtlasFrontier.Short2500
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first7 := (block1 ++ block2 ++ block3).map liftRecord

theorem pilot : unique first7 ∧
    count first7 = ⟨7,15003271,6452,145,147,5,0,5,5,1⟩ ∧
    (first7.map fun r => r.c.delay).sum = 1420 ∧
    (first7.all fun r => decide (2000000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 2200000)) = true :=
  by decide +kernel

end AtlasFrontier.Short2500
