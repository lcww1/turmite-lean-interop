import PilotSixtyFour
import PilotSeventyTwo.Plans
import PilotSeventyTwo.SixtyFive

/-! The initial stage uses the entire previous checkpoint. -/
namespace AtlasFrontier.PilotSeventyTwo
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem start : Segment grid0 rule initial fromSixtyFive 67108864 :=
  PilotSixtyFour.replay

theorem sixtyFive : Segment grid0 rule initial at68157440 68157440 :=
  start.append leg68157440

end AtlasFrontier.PilotSeventyTwo
