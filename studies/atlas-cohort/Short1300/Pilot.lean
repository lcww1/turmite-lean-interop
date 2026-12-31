import Short1300.Batch1
import Short1300.Batch2
import Short1300.Batch3
import Short16.Entry

/-! First nine paths in the new replay range, in roster order. -/
namespace AtlasFrontier.Short1300
open Short16 (Entry liftRecord unique count)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def first9 := (block1 ++ block2 ++ block3).map liftRecord

theorem pilot : unique first9 ∧
    count first9 = ⟨9,9763030,32246,324,325,7,1,6,8,0⟩ ∧
    (first9.map fun r => r.c.delay).sum = 3954 ∧
    (first9.all fun r => decide (1000000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 1150000)) = true :=
  by decide +kernel

end AtlasFrontier.Short1300
