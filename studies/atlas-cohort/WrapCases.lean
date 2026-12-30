import WrapCases.Boundary
import WrapCases.First
import WrapCases.Second
import WrapCases.Third

/-! The two joint gains have complete blank replays. The pure gain
retains an explicit entry condition and stays outside the census. -/
namespace AtlasFrontier.WrapCases
open Short62
set_option autoImplicit false

def both := [LLRRLLLRLRR.result,LRRRRLRRRLLRRR.result]

theorem census : uniqueWords both ∧ count both = ⟨2,3988652,302,10,14,1,1,0,0,0⟩ ∧
    both.countP (fun r => r.contains) = 0 ∧ (both.map fun r => r.c.delay).sum = 59 :=
  by decide +kernel

end AtlasFrontier.WrapCases
