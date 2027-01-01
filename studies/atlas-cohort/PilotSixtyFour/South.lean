import PilotFiftySix
import PilotSixtyFour.Plans
import PilotSixtyFour.FiftySeven

/-! Extend the previous complete blank checkpoint through the first
south landing. Only the subsequent departure needs the new row. -/
namespace AtlasFrontier.PilotSixtyFour
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotTwentyFour (Hit hit_of Exact base_exact noneYet)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem start : Segment grid0 rule initial fromFiftySeven 58720256 :=
  PilotFiftySix.replay

theorem first : Segment grid0 rule initial at59485794 59485794 :=
  start.append leg59485794

theorem first_hit : Hit rule 59485794 (71,-273) .south :=
  hit_of first rfl rfl

theorem fiftySeven : Segment grid1 rule initial at59768832 59768832 :=
  (Continue.Padding.lift_segment first move59485794).append leg59768832

theorem first_profile : Exact rule grid0 noneYet 59485794 :=
  base_exact first.from_blank.2

theorem at_fiftySeven : Exact rule grid0 south 59768832 :=
  first_profile.advance .south (first_hit.edge rfl) fiftySeven.from_blank.2

end AtlasFrontier.PilotSixtyFour
