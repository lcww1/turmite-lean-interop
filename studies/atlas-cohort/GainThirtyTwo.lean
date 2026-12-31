import GainThirtyTwo.Growth
import GainThirtyTwo.Endpoint
import GainThirtyTwo.Mask
import GainTwentyFour

/-! An unconditional 33,554,432-move prefix. The final comparison can
use a guarded partial state, the terminal masks or the supplied full
tape. All three routes still require a continuation. -/
namespace AtlasFrontier.GainThirtyTwo
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR
open GainTwentyFour
open GainSixteen (destination acceptsAll Supported terminal_iff)
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] walk

theorem compact_endpoint : walk (ant band) blank 33554432 = decode tight compact :=
  endpoint.trans reduced

theorem common_replay : Segment destination (ant band) initial wide 33554432 :=
  Continue.Padding.lift_segment (p := widen) replay transported

/-- Equality with the old full state 147 moves before the entrance. -/
def Bridge : Prop :=
  walk (ant band) (decode destination wide) 47114496 =
    decode GainOnly.pad.target GainOnly.late

theorem bridge_iff : GainTwentyFour.Bridge ↔ Bridge :=
  GainFour.residual_iff (n := 8388608) GainTwentyFour.common_replay.from_blank.1
    common_replay.from_blank.1 (decode GainOnly.pad.target GainOnly.late) 47114496

theorem bridge_compact :
    Bridge ↔ walk (ant band) (decode tight compact) 47114496 =
      decode GainOnly.pad.target GainOnly.late := by
  rw [Bridge,common,reduced]

theorem arrival (rest : Bridge) : Arrival 80669075 :=
  GainTwentyFour.arrival (bridge_iff.mpr rest)

theorem verified (rest : Bridge) : Short62.Proved GainOnly.claim :=
  GainTwentyFour.verified (bridge_iff.mpr rest)

/-- Check six masks and the earlier one-cell criterion at the entrance. -/
def MaskedBridge : Prop :=
  ∃ s, walk (ant band) (decode destination wide) 47114643 = decode destination s ∧
    acceptsAll s = true

theorem masked_iff : MaskedBridge ↔
    Supported 80669075 ∧ Arrival 80669075 ∧ Short62.Proved GainOnly.claim := by
  unfold MaskedBridge
  rw [← common_replay.resume 47114643]
  exact terminal_iff (i := 80669023)

theorem masked (rest : MaskedBridge) : Arrival 80669075 ∧ Short62.Proved GainOnly.claim :=
  (masked_iff.mp rest).2

theorem bridge_implies_masked (rest : Bridge) : MaskedBridge :=
  masked_iff.mpr (GainTwentyFour.masked_iff.mp (GainTwentyFour.bridge_implies_masked (bridge_iff.mpr rest)))

theorem prefix_guard (seg : Segment grid Columns.w initial at33554432 33554432) :
    GuardedReplay.Guarded Columns.allow grid Columns.w initial at33554432 33554432 := by
  apply GuardedReplay.of_frame seg
  intro z hz
  simp only [Replay.Frame.Inside,grid,pad1,Continue.Padding.target] at hz
  exact decide_eq_true (Or.inl (by omega : -169 < z.1))

/-- The verified prefix never departs in the forbidden part of the quadrant. -/
theorem guarded : GuardedReplay.Guarded Columns.allow grid (ant band) initial at33554432 33554432 :=
  prefix_guard replay

theorem clear : Clear saved := fun _ off => guarded.blank_off off

abbrev approach := walk (ant band) saved 47114581

theorem approach_eq : GainSixteen.Ray.state 80669013 = approach :=
  replay.resume 47114581

/-- What the stronger, full comparison predicts. This does not assert
the guard on the unverified portion of the trajectory. -/
theorem captured (rest : Bridge) : Projection.view approach = Projection.expected := by
  have h : GainSixteen.Ray.state 80668928 = decode GainOnly.pad.target GainOnly.late :=
    (common_replay.resume 47114496).trans rest
  rw [← approach_eq,show 80669013=80668928+85 by decide,GainSixteen.Ray.join,h]
  exact (Projection.sound Projection.demo).2

/-- No equality to an entire tape at the approach is required. -/
def PartialBridge : Prop :=
  Permitted saved 47114581 ∧ (Projection.view approach).accepts = true

theorem remaining : Permitted saved 47114581 ↔ Permitted blank 80669013 :=
  Projection.permitted_tail (by decide : 33554432+47114581 = 80669013) endpoint guarded.from_blank.2

/-- The previous guarded obligation and the new compressed test are
equivalent, including the requirement on all departures in the gap. -/
theorem partial_iff : GainTwentyFour.ColumnBridge ↔ PartialBridge := by
  have prev := Projection.permitted_tail (by decide : 25165824+55503189 = 80669013)
    GainTwentyFour.LLRRLLR.endpoint GainTwentyFour.guarded.from_blank.2
  exact and_congr (prev.trans remaining.symm) (Projection.view_iff GainTwentyFour.approach_eq approach_eq)

theorem by_partial (rest : PartialBridge) : Arrival 80669075 ∧ Short62.Proved GainOnly.claim :=
  GainTwentyFour.by_columns (partial_iff.mpr rest)

/-- A terminal block may start at any later checked intermediate
state. Its final board need never be supplied as an input. -/
theorem certify {f : Replay.Frame} {a : Snapshot} {m n : Nat} {r : Projection.Reading}
    (length : m+n = 47114581) (prefixOK : Permitted saved m)
    (eq : walk Columns.w saved m = decode f a)
    (run : Projection.capture f a n = some r) (ok : r.accepts = true) : PartialBridge := by
  obtain ⟨inside,result⟩ := Projection.sound run
  rw [← eq] at inside result
  have join (i : Nat) :
      walk Columns.w saved (m+i) = walk Columns.w (walk Columns.w saved m) i := by
    induction i with
    | zero => rw [Nat.add_zero,walk]
    | succ i ih => rw [Nat.add_succ,walk,walk,ih]
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases early : i < m
    · exact prefixOK i early
    have suffix := inside (i-m) (by omega)
    unfold pos at suffix
    rw [← join,show m+(i-m)=i by omega] at suffix
    exact suffix
  unfold approach
  rw [← length,join,result]
  exact ok

/-- A valid checkpoint admits the one-mask test. Validity follows from
reaching it by actual replay and requires no global scan. -/
theorem certify_fast {a : Snapshot} {m n : Nat}
    (length : m+n = 47114581) (prefixOK : Permitted saved m)
    (eq : walk Columns.w saved m = decode Projection.aligned a)
    (ok : Bits.fast a n = true) : PartialBridge := by
  have later := valid_walk (Projection.valid_at endpoint) m
  rw [eq] at later
  obtain ⟨r,run,yes⟩ := (Bits.fast_iff a n later).mp ok
  exact certify length prefixOK eq run yes

end AtlasFrontier.GainThirtyTwo
