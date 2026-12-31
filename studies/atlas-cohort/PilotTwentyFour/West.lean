import PilotSixteen
import PilotTwentyFour.Plans
import PilotTwentyFour.Seventeen

/-! A one-sided continuation from the preceding blank proof. -/
namespace AtlasFrontier.PilotTwentyFour
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem start : Segment grid0 rule initial fromSeventeen 16777216 :=
  PilotSixteen.replay

theorem first : Segment grid0 rule initial at17252713 17252713 :=
  start.append leg17252713

theorem first_hit : Hit rule 17252713 (-177,68) .west :=
  hit_of first rfl rfl

theorem full_state : decode grid1 after17252713 = decode grid0 at17252713 :=
  Continue.Padding.decode_eq move17252713

theorem widened : Segment grid1 rule initial after17252713 17252713 :=
  Continue.Padding.lift_segment first move17252713

theorem seventeen : Segment grid1 rule initial at17825792 17825792 :=
  widened.append leg17825792

theorem first_profile : Exact rule grid0 noneYet 17252713 :=
  base_exact first.from_blank.2

theorem at_seventeen : Exact rule grid0 west 17825792 :=
  first_profile.advance .west (first_hit.edge rfl) seventeen.from_blank.2

end AtlasFrontier.PilotTwentyFour
