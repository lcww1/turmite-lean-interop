import PilotEight
import PilotSixteen.Margins
import PilotSixteen.Nine
import PilotSixteen.Ten
import PilotSixteen.Eleven
import PilotSixteen.Twelve

/-! Join to the preceding proof at the full 8,388,608-move state,
take the first west exit and rekey the tape in a larger frame. -/
namespace AtlasFrontier.PilotSixteen
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem start : Segment grid5 rule initial fromNine 8388608 :=
  PilotEight.replay

theorem nine : Segment grid5 rule initial at9437184 9437184 :=
  start.append leg9437184

theorem ten : Segment grid5 rule initial at10485760 10485760 :=
  nine.append leg10485760

theorem eleven : Segment grid5 rule initial at11534336 11534336 :=
  ten.append leg11534336

theorem first : Segment grid5 rule initial at12247105 12247105 :=
  eleven.append leg12247105

theorem west5 : PilotEight.WestExit rule 5 12247105 84 :=
  PilotEight.west_of first rfl rfl

theorem full_state : decode grid6 after12247105 = decode grid5 at12247105 :=
  Continue.Padding.decode_eq move12247105

theorem twelve : Segment grid6 rule initial at12582912 12582912 :=
  (Continue.Padding.lift_segment first move12247105).append leg12582912

end AtlasFrontier.PilotSixteen
