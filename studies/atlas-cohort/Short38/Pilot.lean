import Short38.Batch1
import Short38.Batch2
import Short38.Batch3
import Short38.Batch4
import Short62.Census
import Short62.Other

/-! First 22 primitive words above 5,000 and through 10,000 replay moves. -/
namespace AtlasFrontier.Short38
open Short62
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def first22 := block1 ++ block2 ++ block3 ++ block4

theorem pilot : uniqueWords first22 ∧
    count first22 = ⟨22,151584,12838,432,442,11,4,10,13,1⟩ ∧
    first22.all (fun r => decide (5000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 10000)) = true ∧
    (first22.map fun r => r.c.delay).sum = 3908 := by decide +kernel

theorem pilot_loss :
    (first22.filter (fun r => decide (r.c.boxes + 1 < r.c.cap)) |>.map fun r => r.c.spelling) =
      ["LLLRRRLLLLRRLLRL"] ∧
    (first22.countP fun r => r.contains) = 16 ∧
    first22.countP extra = 2 := by decide +kernel

end AtlasFrontier.Short38
