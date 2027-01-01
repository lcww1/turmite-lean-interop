import PilotFortyEight
import PilotFiftySix.Plans
import PilotFiftySix.FortyNine

/-! Extend the previous complete blank checkpoint through the first
north landing. Only the subsequent departure needs the new row. -/
namespace AtlasFrontier.PilotFiftySix
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotTwentyFour (Hit hit_of Exact base_exact noneYet)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem start : Segment grid0 rule initial fromFortyNine 50331648 :=
  PilotFortyEight.replay

theorem first : Segment grid0 rule initial at51253540 51253540 :=
  start.append leg51253540

theorem first_hit : Hit rule 51253540 (72,240) .north :=
  hit_of first rfl rfl

theorem fortyNine : Segment grid1 rule initial at51380224 51380224 :=
  (Continue.Padding.lift_segment first move51253540).append leg51380224

theorem first_profile : Exact rule grid0 noneYet 51253540 :=
  base_exact first.from_blank.2

theorem at_fortyNine : Exact rule grid0 north 51380224 :=
  first_profile.advance .north (first_hit.edge rfl) fortyNine.from_blank.2

end AtlasFrontier.PilotFiftySix
