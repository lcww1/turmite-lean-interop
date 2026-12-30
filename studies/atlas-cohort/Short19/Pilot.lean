import Short19.Batch1
import Short19.Batch2
import Short19.Batch3
import Short16.Entry

/-! First ten paths in the new replay range, in roster order. -/
namespace AtlasFrontier.Short19
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first10 := (block1 ++ block2 ++ block3).map liftRecord

theorem pilot : unique first10 ∧
    count first10 = ⟨10,1898219,7358,203,206,9,2,7,7,0⟩ ∧
    (first10.map fun r => r.c.delay).sum = 799 ∧
    (first10.all fun r => decide (175000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 200000)) = true :=
  by decide +kernel

end AtlasFrontier.Short19
