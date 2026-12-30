import GainFour.Growth
import GainFour.Endpoint
import GainOnly

/-! Resume the existing masked entry and all-lag certificates from the
later checkpoint. The middle interval is still a hypothesis. -/
namespace AtlasFrontier.GainFour
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem compact_endpoint : walk (ant band) blank 4194304 = decode tight compact :=
  endpoint.trans reduced

theorem common_replay : Segment GainOnly.pad.target (ant band) initial wide 4194304 :=
  Continue.Padding.lift_segment (p := widen) replay transported

/-- In the frame used for both terminal snapshots and the six masks. -/
def Bridge : Prop :=
  walk (ant band) (decode GainOnly.pad.target wide) 76474624 =
    decode GainOnly.pad.target GainOnly.late

/-- Exactly 2,097,152 moves leave the old premise. Both directions hold. -/
theorem bridge_iff : GainOnly.Bridge ↔ Bridge := by
  have early : Segment GainOnly.pad.target (ant band) initial GainOnly.wide 2097152 :=
    Continue.Padding.lift_segment (p := GainOnly.pad) GainOnly.LLRRLLR.replay GainOnly.transported
  exact residual_iff (n := 2097152) early.from_blank.1 common_replay.from_blank.1
    (decode GainOnly.pad.target GainOnly.late) 76474624

/-- An extension need not take the immediate jump to the full terminal frame. -/
theorem bridge_local :
    Bridge ↔ walk (ant band) (decode grid at4194304) 76474624 =
      decode GainOnly.pad.target GainOnly.late := by
  rw [Bridge,common]

theorem arrival (rest : Bridge) : Arrival 80669075 :=
  GainOnly.arrival (bridge_iff.mpr rest)

theorem verified (rest : Bridge) : Short62.Proved GainOnly.claim :=
  GainOnly.verified (bridge_iff.mpr rest)

/-- An alternative route to the onset hypothesis. A different final tape
may pass the same six masks without reproducing the late checkpoint. -/
theorem masked {s : Snapshot}
    (rest : walk (ant band) (decode GainOnly.pad.target wide) 76474771 =
      decode GainOnly.pad.target s)
    (checks : GainOnly.accepts start GainOnly.tests s = true) : Arrival 80669075 :=
  GainOnly.at_clock ((common_replay.resume 76474771).trans rest) checks

end AtlasFrontier.GainFour
