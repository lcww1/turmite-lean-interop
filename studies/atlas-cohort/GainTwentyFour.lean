import GainTwentyFour.Growth
import GainTwentyFour.Endpoint
import GainTwentyFour.Height
import GainTwentyFour.Clocks
import GainSixteen

/-! The unconditional result covers 25,165,824 moves. Three possible
continuations would each certify the same four clocks from blank.
The missing continuation is an explicit hypothesis in each case. -/
namespace AtlasFrontier.GainTwentyFour
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR
open GainSixteen (destination acceptsAll Supported terminal_iff)
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] walk

theorem compact_endpoint : walk (ant band) blank 25165824 = decode tight compact :=
  endpoint.trans reduced

theorem common_replay : Segment destination (ant band) initial wide 25165824 :=
  Continue.Padding.lift_segment (p := widen) replay transported

/-- Equality with the old full state 147 moves before the entrance. -/
def Bridge : Prop :=
  walk (ant band) (decode destination wide) 55503104 =
    decode GainOnly.pad.target GainOnly.late

theorem bridge_iff : GainSixteen.Bridge ↔ Bridge :=
  GainFour.residual_iff (n := 8388608) GainSixteen.common_replay.from_blank.1
    common_replay.from_blank.1 (decode GainOnly.pad.target GainOnly.late) 55503104

theorem bridge_compact :
    Bridge ↔ walk (ant band) (decode tight compact) 55503104 =
      decode GainOnly.pad.target GainOnly.late := by
  rw [Bridge,common,reduced]

theorem arrival (rest : Bridge) : Arrival 80669075 :=
  GainSixteen.arrival (bridge_iff.mpr rest)

theorem verified (rest : Bridge) : Short62.Proved GainOnly.claim :=
  GainSixteen.verified (bridge_iff.mpr rest)

/-- Check six masks and the earlier one-cell criterion at the entrance. -/
def MaskedBridge : Prop :=
  ∃ s, walk (ant band) (decode destination wide) 55503251 = decode destination s ∧
    acceptsAll s = true

theorem masked_iff : MaskedBridge ↔
    Supported 80669075 ∧ Arrival 80669075 ∧ Short62.Proved GainOnly.claim := by
  unfold MaskedBridge
  rw [← common_replay.resume 55503251]
  exact terminal_iff (i := 80669023)

theorem masked (rest : MaskedBridge) : Arrival 80669075 ∧ Short62.Proved GainOnly.claim :=
  (masked_iff.mp rest).2

theorem bridge_implies_masked (rest : Bridge) : MaskedBridge :=
  masked_iff.mpr (GainSixteen.masked_iff.mp (GainSixteen.bridge_implies_masked (bridge_iff.mpr rest)))

theorem prefix_guard (seg : Segment grid Columns.w initial at25165824 25165824) :
    GuardedReplay.Guarded Columns.allow grid Columns.w initial at25165824 25165824 := by
  apply GuardedReplay.of_frame seg
  intro z hz
  simp only [Replay.Frame.Inside,grid,pad3,Continue.Padding.target] at hz
  exact decide_eq_true (Or.inl (by omega : -169 < z.1))

/-- The verified prefix never departs in the forbidden part of the quadrant. -/
theorem guarded : GuardedReplay.Guarded Columns.allow grid (ant band) initial at25165824 25165824 :=
  prefix_guard replay

theorem clear : Clear saved := fun _ off => guarded.blank_off off

abbrev approach := walk (ant band) saved 55503189

theorem approach_eq : GainSixteen.Ray.state 80669013 = approach :=
  replay.resume 55503189

/-- If the supplied late state is reached, its next 85 moves agree
with the proposed approach. No inference about the intermediate
departure history is needed. -/
theorem supplied (rest : Bridge) : approach = Supplied.proposed := by
  have h : GainSixteen.Ray.state 80668928 = decode GainOnly.pad.target GainOnly.late :=
    (common_replay.resume 55503104).trans rest
  rw [← approach_eq,show 80669013=80668928+85 by decide,GainSixteen.Ray.join,h]
  exact Supplied.guarded.segment.destination

theorem representative (rest : Bridge) : Columns.Represents approach 364 := by
  have eq := supplied rest
  rw [eq]
  exact Supplied.trace

/-- The third route uses a departure guard on the continuation. At the
end it checks 31 phases and six turns, with no global support test. -/
def ColumnBridge : Prop :=
  Permitted saved 55503189 ∧ Probe.pose approach = Columns.top ∧
    Columns.Digits approach ∧ Columns.Right approach

theorem column_iff : ColumnBridge ↔
    Permitted saved 55503189 ∧ Probe.pose approach = Columns.top ∧ Arrival 80669075 := by
  unfold ColumnBridge
  refine and_congr_right fun ok => and_congr_right fun head => ?_
  exact (continued_iff approach_eq (untouched clear ok) head).symm

theorem by_columns (rest : ColumnBridge) : Arrival 80669075 ∧ Short62.Proved GainOnly.claim := by
  obtain ⟨ok,head,hit⟩ := column_iff.mp rest
  exact ⟨hit,continued_clocks approach_eq (untouched clear ok) head hit⟩

/-- A checker can resume in any frame that represents the saved state. -/
theorem certify {f : Replay.Frame} {a b : Snapshot}
    (eq : saved = decode f a)
    (run : GuardedReplay.Guarded Columns.allow f (ant band) a b 55503189)
    (test : accepts f b = true) : ColumnBridge := by
  have endAt : approach = decode f b := by unfold approach; rw [eq,run.segment.destination]
  refine ⟨?_,?_⟩
  · rw [eq]; exact run.inside
  · rw [endAt]; exact (tested f b).mp test

end AtlasFrontier.GainTwentyFour
