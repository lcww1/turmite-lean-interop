import GainOnly.Terminal
import GainOnly.LLRRLLR.Shared

/-! Reuse all verified moves in the larger frame. -/
namespace AtlasFrontier.GainOnly
open TurmiteInterop TurmiteInterop.SparseReplay LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem transported : pad.check LLRRLLR.at2097152 wide = true := by decide +kernel

/-- Exactly the missing moves. Only endpoint equality is required. -/
def Bridge : Prop :=
  walk (ant band) (decode pad.target wide) 78571776 = decode pad.target late

theorem from_prefix (early : Segment LLRRLLR.frame LLRRLLR.rule initial
    LLRRLLR.at2097152 2097152) (rest : Bridge) :
    walk (ant band) blank 80668928 = decode pad.target late := by
  have lifted : Segment pad.target (ant band) initial wide 2097152 :=
    Continue.Padding.lift_segment (p := pad) early transported
  exact (lifted.resume 78571776).trans rest

end AtlasFrontier.GainOnly
