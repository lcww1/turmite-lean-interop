import PilotTwentyFour
import PilotThirtyTwo.Plans
import PilotThirtyTwo.TwentyFive
import PilotThirtyTwo.TwentySix

/-! The first eastward extension, reusing the entire preceding replay. -/
namespace AtlasFrontier.PilotThirtyTwo
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotTwentyFour (Hit hit_of Exact base_exact noneYet)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem start : Segment grid0 rule initial fromTwentyFive 25165824 :=
  PilotTwentyFour.replay

theorem twentyFive : Segment grid0 rule initial at26214400 26214400 :=
  start.append leg26214400

theorem first : Segment grid0 rule initial at27178147 27178147 :=
  twentyFive.append leg27178147

theorem first_hit : Hit rule 27178147 (192,-75) .east :=
  hit_of first rfl rfl

theorem full_state : decode grid1 after27178147 = decode grid0 at27178147 :=
  Continue.Padding.decode_eq move27178147

theorem widened : Segment grid1 rule initial after27178147 27178147 :=
  Continue.Padding.lift_segment first move27178147

theorem twentySix : Segment grid1 rule initial at27262976 27262976 :=
  widened.append leg27262976

theorem first_profile : Exact rule grid0 noneYet 27178147 :=
  base_exact first.from_blank.2

theorem at_twentySix : Exact rule grid0 east 27262976 :=
  first_profile.advance .east (first_hit.edge rfl) twentySix.from_blank.2

end AtlasFrontier.PilotThirtyTwo
