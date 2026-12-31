import GainForty.Milestone
import GainForty.Endpoint
import GainForty.Stages
import GainForty.Placements
import GainThirtyTwo

/-! An unconditional 42,074,112-move prefix. The final comparison can
use a guarded partial state, the terminal masks or the supplied full
tape. All three routes still require a continuation. -/
namespace AtlasFrontier.GainForty
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR
open GainTwentyFour
open GainSixteen (destination acceptsAll Supported terminal_iff)
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] walk

theorem compact_endpoint : walk (ant band) blank 42074112 = decode tight compact :=
  endpoint.trans reduced

theorem common_replay : Segment destination (ant band) initial wide 42074112 :=
  Continue.Padding.lift_segment (p := widen) replay transported

/-- Equality with the old full state 147 moves before the entrance. -/
def Bridge : Prop :=
  walk (ant band) (decode destination wide) 38594816 =
    decode GainOnly.pad.target GainOnly.late

theorem bridge_iff : GainThirtyTwo.Bridge ↔ Bridge :=
  GainFour.residual_iff (n := 8519680) GainThirtyTwo.common_replay.from_blank.1
    common_replay.from_blank.1 (decode GainOnly.pad.target GainOnly.late) 38594816

theorem bridge_compact :
    Bridge ↔ walk (ant band) (decode tight compact) 38594816 =
      decode GainOnly.pad.target GainOnly.late := by
  rw [Bridge,common,reduced]

theorem arrival (rest : Bridge) : Arrival 80669075 :=
  GainThirtyTwo.arrival (bridge_iff.mpr rest)

theorem verified (rest : Bridge) : Short62.Proved GainOnly.claim :=
  GainThirtyTwo.verified (bridge_iff.mpr rest)

/-- Check six masks and the earlier one-cell criterion at the entrance. -/
def MaskedBridge : Prop :=
  ∃ s, walk (ant band) (decode destination wide) 38594963 = decode destination s ∧
    acceptsAll s = true

theorem masked_iff : MaskedBridge ↔
    Supported 80669075 ∧ Arrival 80669075 ∧ Short62.Proved GainOnly.claim := by
  unfold MaskedBridge
  rw [← common_replay.resume 38594963]
  exact terminal_iff (i := 80669023)

theorem masked (rest : MaskedBridge) : Arrival 80669075 ∧ Short62.Proved GainOnly.claim :=
  (masked_iff.mp rest).2

theorem bridge_implies_masked (rest : Bridge) : MaskedBridge :=
  masked_iff.mpr (GainThirtyTwo.masked_iff.mp (GainThirtyTwo.bridge_implies_masked (bridge_iff.mpr rest)))

theorem clear : Clear saved := fun _ off => guarded.blank_off off

abbrev approach := walk (ant band) saved 38594901

theorem approach_eq : GainSixteen.Ray.state 80669013 = approach :=
  replay.resume 38594901

/-- What the stronger, full comparison predicts. This does not assert
the guard on the unverified portion of the trajectory. -/
theorem captured (rest : Bridge) : GainThirtyTwo.Projection.view approach = GainThirtyTwo.Projection.expected := by
  have h : GainSixteen.Ray.state 80668928 = decode GainOnly.pad.target GainOnly.late :=
    (common_replay.resume 38594816).trans rest
  rw [← approach_eq,show 80669013=80668928+85 by decide,GainSixteen.Ray.join,h]
  exact (GainThirtyTwo.Projection.sound GainThirtyTwo.Projection.demo).2

/-- No equality to an entire tape at the approach is required. -/
def PartialBridge : Prop :=
  Permitted saved 38594901 ∧ (GainThirtyTwo.Projection.view approach).accepts = true

theorem remaining : Permitted saved 38594901 ↔ Permitted blank 80669013 :=
  GainThirtyTwo.Projection.permitted_tail (by decide : 42074112+38594901 = 80669013) endpoint guarded.from_blank.2

/-- The longer prefix removes 8,519,680 guard checks while preserving
the previous obligation exactly. -/
theorem partial_iff : GainThirtyTwo.PartialBridge ↔ PartialBridge := by
  refine and_congr (GainThirtyTwo.remaining.trans remaining.symm) ?_
  rw [← GainThirtyTwo.approach_eq,← approach_eq]

theorem by_partial (rest : PartialBridge) : Arrival 80669075 ∧ Short62.Proved GainOnly.claim :=
  GainThirtyTwo.by_partial (partial_iff.mpr rest)

/-- A terminal block may start at any later checked intermediate
state. Its final board need never be supplied as an input. -/
theorem certify {f : Replay.Frame} {a : Snapshot} {m n : Nat} {r : GainThirtyTwo.Projection.Reading}
    (length : m+n = 38594901) (prefixOK : Permitted saved m)
    (eq : walk Columns.w saved m = decode f a)
    (run : GainThirtyTwo.Projection.capture f a n = some r) (ok : r.accepts = true) : PartialBridge := by
  obtain ⟨inside,result⟩ := GainThirtyTwo.Projection.sound run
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

/-- Any single-tile layout admits the same mask test. Reaching a
checkpoint by replay supplies validity without scanning the tape. -/
theorem certify_fast {f : Replay.Frame} {a : Snapshot} {m n : Nat}
    (one : GainThirtyTwo.Projection.Single f) (width : f.bits = 3)
    (length : m+n = 38594901) (prefixOK : Permitted saved m)
    (eq : walk Columns.w saved m = decode f a)
    (ok : Relocate.fast f a n = true) : PartialBridge := by
  have later := valid_walk (GainThirtyTwo.Projection.valid_at endpoint) m
  rw [eq] at later
  obtain ⟨r,run,yes⟩ := (Relocate.fast_iff one width a n later).mp ok
  exact certify length prefixOK eq run yes

/-- Every one of the 56 proposed 400 × 400 origins contains the full
verified departure path. The guarded checker would reach an encoding
of the same state in each of them, without replaying 56 separate runs. -/
theorem relocated (o : Cell) (ok : o ∈ GainThirtyTwo.Projection.origins) :
    ∃ b, GuardedReplay.loop Columns.allow (GainThirtyTwo.Projection.frame o)
      (ant band) 42074112 (MovingReplay.Cursor.start initial) = some b ∧
        saved = decode (GainThirtyTwo.Projection.frame o) b := by
  let f := GainThirtyTwo.Projection.frame o
  have fits : Octa.Repack.contains f grid := by
    obtain ⟨lo,hi,_⟩ := (GainThirtyTwo.Projection.placements.2.2 o).mp ok
    simp only [f,GainThirtyTwo.Projection.frame,Octa.Repack.contains,grid,pad1,
      Continue.Padding.target,Continue.Padding.height,Continue.Padding.width,
      Replay.Frame.Inside] at lo hi ⊢
    omega
  have ready : ∃ b, GuardedReplay.loop Columns.allow f (ant band)
      42074112 (MovingReplay.Cursor.start initial) = some b := by
    rw [Guard.success_iff,SparseReplay.start]
    exact ⟨GainFour.covers replay (Nat.le_refl _) fits,
      GainEight.alphabet_bound (by decide : (ant band).turns.length ≤ 2^3),guarded.from_blank.2⟩
  obtain ⟨b,h⟩ := ready
  exact ⟨b,h,endpoint.symm.trans (GuardedReplay.sound h).from_blank.1⟩

/-- The mask test is exact for the remaining guarded obligation, with the
sole additional requirement that the continuation fit the selected frame.
This theorem does not assert that it does. -/
theorem terminal_exact {f : Replay.Frame} {a : Snapshot}
    (one : GainThirtyTwo.Projection.Single f) (width : f.bits = 3)
    (eq : saved = decode f a) :
    Relocate.fast f a 38594901 = true ↔ GainEight.Space Columns.w f saved 38594901 ∧
      PartialBridge := by
  have valid : Valid Columns.w saved := GainThirtyTwo.Projection.valid_at endpoint
  rw [eq] at valid
  rw [Relocate.fast_exact one width _ _ valid,← eq]
  rfl

end AtlasFrontier.GainForty
