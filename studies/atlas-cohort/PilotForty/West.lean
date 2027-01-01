import PilotThirtyTwo
import PilotForty.Plans
import PilotForty.ThirtyThree

/-! First extend the complete preceding replay to its western exit. -/
namespace AtlasFrontier.PilotForty
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotTwentyFour (Hit hit_of Exact base_exact noneYet)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem start : Segment grid0 rule initial fromThirtyThree 33554432 :=
  PilotThirtyTwo.replay

theorem first : Segment grid0 rule initial at33628949 33628949 :=
  start.append leg33628949

theorem first_hit : Hit rule 33628949 (-225,98) .west :=
  hit_of first rfl rfl

theorem full_state : decode grid1 after33628949 = decode grid0 at33628949 :=
  Continue.Padding.decode_eq move33628949

theorem widened : Segment grid1 rule initial after33628949 33628949 :=
  Continue.Padding.lift_segment first move33628949

theorem thirtyThree : Segment grid1 rule initial at34603008 34603008 :=
  widened.append leg34603008

theorem first_profile : Exact rule grid0 noneYet 33628949 :=
  base_exact first.from_blank.2

theorem at_thirtyThree : Exact rule grid0 west 34603008 :=
  first_profile.advance .west (first_hit.edge rfl) thirtyThree.from_blank.2

end AtlasFrontier.PilotForty
