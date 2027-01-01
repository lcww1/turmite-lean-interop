import PilotForty
import PilotFortyEight.Plans
import PilotFortyEight.FortyOne

/-! Both opposite exits occur in the first stage. The intervening
7,170 moves include only one endpoint of the original block schedule. -/
namespace AtlasFrontier.PilotFortyEight
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotTwentyFour (Hit hit_of Exact base_exact noneYet)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem start : Segment grid0 rule initial fromFortyOne 41943040 :=
  PilotForty.replay

theorem first : Segment grid0 rule initial at42693824 42693824 :=
  start.append leg42693824

theorem first_hit : Hit rule 42693824 (56,224) .north :=
  hit_of first rfl rfl

theorem widened : Segment grid1 rule initial after42693824 42693824 :=
  Continue.Padding.lift_segment first move42693824

theorem second : Segment grid1 rule initial at42700994 42700994 :=
  widened.append leg42700994

theorem second_hit : Hit rule 42700994 (49,-241) .south :=
  hit_of second rfl rfl

theorem fortyOne : Segment grid2 rule initial at42991616 42991616 :=
  (Continue.Padding.lift_segment second move42700994).append leg42991616

theorem first_profile : Exact rule grid0 noneYet 42693824 :=
  base_exact first.from_blank.2

theorem second_profile : Exact rule grid0 north 42700994 :=
  first_profile.advance .north (first_hit.edge rfl) second.from_blank.2

theorem at_fortyOne : Exact rule grid0 south 42991616 :=
  second_profile.advance .south (second_hit.edge rfl) fortyOne.from_blank.2

end AtlasFrontier.PilotFortyEight
