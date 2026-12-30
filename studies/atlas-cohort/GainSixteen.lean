import GainSixteen.Growth
import GainSixteen.Endpoint
import GainSixteen.Condition
import GainSixteen.SeedOnsets
import GainEight

/-! Resume the gain study on three-bit tiles, using either the old full
late-state equality or a local test at the observation clock. The middle
of the blank trajectory is still unverified. -/
namespace AtlasFrontier.GainSixteen
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536

theorem compact_endpoint : walk (ant band) blank 16777216 = decode tight compact :=
  endpoint.trans reduced

theorem common_replay : Segment destination (ant band) initial wide 16777216 :=
  Continue.Padding.lift_segment (p := widen) replay transported

/-- The earlier terminal certificate starts 147 moves before the entrance.
The equality is between mathematical states, with no common width required. -/
def Bridge : Prop :=
  walk (ant band) (decode destination wide) 63891712 =
    decode GainOnly.pad.target GainOnly.late

theorem bridge_iff : GainEight.Bridge ↔ Bridge :=
  GainFour.residual_iff (n := 8388608) GainEight.common_replay.from_blank.1
    common_replay.from_blank.1 (decode GainOnly.pad.target GainOnly.late) 63891712

theorem bridge_compact :
    Bridge ↔ walk (ant band) (decode tight compact) 63891712 =
      decode GainOnly.pad.target GainOnly.late := by
  rw [Bridge,common,reduced]

theorem arrival (rest : Bridge) : Arrival 80669075 :=
  GainEight.arrival (bridge_iff.mpr rest)

theorem verified (rest : Bridge) : Short62.Proved GainOnly.claim :=
  GainEight.verified (bridge_iff.mpr rest)

/-- Alternatively, resume directly in the three-bit entrance frame.
Only the final support, pose, six masks and one extra digit matter. -/
def MaskedBridge : Prop :=
  ∃ s, walk (ant band) (decode destination wide) 63891859 = decode destination s ∧
    acceptsAll s = true

theorem masked_iff : MaskedBridge ↔
    Supported 80669075 ∧ Arrival 80669075 ∧ Short62.Proved GainOnly.claim := by
  unfold MaskedBridge
  rw [← common_replay.resume 63891859]
  exact terminal_iff (i := 80669023)

theorem masked (rest : MaskedBridge) : Arrival 80669075 ∧ Short62.Proved GainOnly.claim :=
  (masked_iff.mp rest).2

/-- A direct compact-frame route may be easier for a different checker. -/
theorem masked_compact {s : Snapshot}
    (rest : walk (ant band) (decode tight compact) 63891859 = decode destination s)
    (checks : acceptsAll s = true) : Arrival 80669075 ∧ Short62.Proved GainOnly.claim := by
  apply masked
  exact ⟨s,by rw [common,reduced]; exact rest,checks⟩

theorem bridge_implies_masked (rest : Bridge) : MaskedBridge := by
  have early : Ray.state 80668928 = decode GainOnly.pad.target GainOnly.late :=
    (common_replay.resume 63891712).trans rest
  have late : Ray.state (80668928+147) = decode GainOnly.pad.target GainOnly.atClock := by
    rw [Ray.join,early]
    exact GainOnly.terminal.destination
  refine masked_iff.mpr ⟨?_,arrival rest,verified rest⟩
  change Supported (80668928+147)
  unfold Supported
  rw [late]
  exact (Balance.fits_decode GainOnly.pad.target GainOnly.atClock).1

end AtlasFrontier.GainSixteen
