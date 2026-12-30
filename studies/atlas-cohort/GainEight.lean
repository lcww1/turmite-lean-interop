import GainEight.Growth
import GainEight.Endpoint
import GainFour

/-! The seven-phase rule needs three bits per occupied site. The old four-bit
entrance checker is unchanged. Continuation is over mathematical states. -/
namespace AtlasFrontier.GainEight
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536

theorem compact_endpoint : walk (ant band) blank 8388608 = decode tight compact :=
  endpoint.trans reduced

/-- A concrete three-bit checkpoint in the original alignment. It can be
used with Segment.append or checked padding for the next extension. -/
theorem aligned_replay : Segment three (ant band) initial aligned 8388608 := by
  constructor
  · rw [SparseReplay.start,endpoint,aligned_eq]
  · rw [SparseReplay.start]; exact replay.from_blank.2

theorem common_replay : Segment GainOnly.pad.target (ant band) initial wide 8388608 :=
  Continue.Padding.lift_segment (p := widen) replay transported

/-- The middle of the walk is still unverified. -/
def Bridge : Prop :=
  walk (ant band) (decode GainOnly.pad.target wide) 72280320 =
    decode GainOnly.pad.target GainOnly.late

/-- Remove exactly the newly verified moves from the previous obligation. -/
theorem bridge_iff : GainFour.Bridge ↔ Bridge :=
  GainFour.residual_iff (n := 4194304) GainFour.common_replay.from_blank.1
    common_replay.from_blank.1 (decode GainOnly.pad.target GainOnly.late) 72280320

/-- The smaller three-bit tape can be used as a starting point even if
later steps require a larger replay frame or a different tile alignment. -/
theorem bridge_compact :
    Bridge ↔ walk (ant band) (decode tight compact) 72280320 =
      decode GainOnly.pad.target GainOnly.late := by
  rw [Bridge,common,reduced]

theorem arrival (rest : Bridge) : Arrival 80669075 :=
  GainFour.arrival (bridge_iff.mpr rest)

theorem verified (rest : Bridge) : Short62.Proved GainOnly.claim :=
  GainFour.verified (bridge_iff.mpr rest)

/-- A direct route to the gain result via the original six tile tests. -/
theorem masked {s : Snapshot}
    (rest : walk (ant band) (decode tight compact) 72280467 =
      decode GainOnly.pad.target s)
    (checks : GainOnly.accepts start GainOnly.tests s = true) : Arrival 80669075 := by
  have resume := common_replay.resume 72280467
  rw [common,reduced] at resume
  exact GainOnly.at_clock (resume.trans rest) checks

end AtlasFrontier.GainEight
