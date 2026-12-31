import GainFiftySix.Chain
import GainFiftySix.Profile
import GainFiftySix.Layout
import GainFiftySix.Population
import GainFiftySix.Threshold
import GainFiftySix.Continuation

/-! An unconditional prefix from blank. Exactly 86 timed records answer
all northwest queries to the west of the cut, but for any one horizon
fourteen sites suffice. The remaining approach to the highway is conditional. -/
namespace AtlasFrontier.GainFiftySix
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open LLRRLLR LastFailure.LLRRLLR GainTwentyFour GainTwentyFour.Columns
open GainForty.Records
open GainSixteen (destination acceptsAll Supported terminal_iff)
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] walk

theorem replay : Segment grid w initial at58720256 58720256 :=
  checked58720256.reaches

theorem endpoint : walk w blank 58720256 = saved := replay.from_blank.1

theorem pose : path 58720256 = (44,42) ∧ (walk w blank 58720256).heading = .north := by
  unfold path pos
  rw [endpoint]
  decide +kernel

theorem coverage : Cover path 58720256 (-169) ledger := checked58720256.finish first

theorem quadrants : Exact path 58720256 (-169) ledger := coverage.exact_log

theorem records (i : Nat) :
    (i,path i) ∈ ledger ↔ i < 58720256 ∧ (path i).1 ≤ -169 ∧ ¬ Hits path i (path i) :=
  coverage.record_iff first i

/-- Even a log with artificial times or sites needs all 86 actual records. -/
theorem minimal {ys : Log} (ok : Exact path 58720256 (-169) ys) :
    ledger ⊆ ys ∧ 86 ≤ ys.length := by
  have sub := coverage.necessary first ok
  exact ⟨sub,counts.1 ▸ counts.2.1.length_le_of_subset sub⟩

/-- Recalculate the minimum for just one prefix. -/
theorem fixed {n : Nat} (le : n ≤ 58720256) :
    Fixed path n (-169) (profile ledger n) ∧ (profile ledger n).length ≤ 14 := by
  have h := check.fixed profile_check quadrants le
  exact ⟨h,(check.forced profile_check quadrants le h).2.2⟩

theorem forced {n : Nat} (le : n ≤ 58720256) {ys : List Cell} (ok : Fixed path n (-169) ys) :
    profile ledger n ⊆ ys ∧ (profile ledger n).length ≤ ys.length := by
  have h := check.forced profile_check quadrants le ok
  exact ⟨h.1,h.2.1⟩

/-- A single prefix requires fourteen sites exactly after the last record. -/
theorem fourteen_required {n : Nat} (le : n ≤ 58720256) :
    (∀ ys, Fixed path n (-169) ys → 14 ≤ ys.length) ↔ 58338087 < n := by
  rw [← fourteen_iff]
  constructor
  · exact fun all => Nat.le_antisymm (fixed le).2 (all _ (fixed le).1)
  intro size ys ok
  exact size ▸ (forced le ok).2

theorem final_profile {n : Nat} (late : 58338087 < n) (le : n ≤ 58720256) :
    Fixed path n (-169) final ∧ ∀ ys, Fixed path n (-169) ys → final ⊆ ys ∧ 14 ≤ ys.length := by
  refine ⟨final_eq late ▸ (fixed le).1,?_⟩
  intro ys ok
  have h := forced le ok
  rw [final_eq late] at h
  exact h

theorem first_exit :
    (∀ i, i < 53490032 → grid0.Inside (path i)) ∧ path 53490032 = (34,176) ∧
    (walk w blank 53490032).heading = .north ∧ ¬ grid0.Inside (path 53490032) :=
  exit checked53490032.reaches

theorem hit : path 58337301 = (-169,90) := contact coverage

theorem turn :
    (walk w blank 58337301).heading = .west ∧ path 58337302 = (-169,89) ∧
    (walk w blank 58337302).heading = .south := by
  unfold path pos
  rw [checked58337301.reaches.from_blank.1,checked58337302.reaches.from_blank.1]
  decide +kernel

/-- A first occurrence plus exclusion from all later departures. -/
theorem once : Once := by
  have a := restricted (by decide) stage58337309
  have b := restricted (by decide) stage58337323
  have c := restricted (by decide) stage58337337
  have d := restricted (by decide) stage58338087
  have e := restricted (by decide) stage58720256
  exact isolated coverage checked58337302.reaches ((((a.append b).append c).append d).append e)

theorem sample_iff {i : Nat} (lt : i < 58720256) : path i ∈ sample ↔ i = 58337301 :=
  probe_once once hit lt

theorem rank {n : Nat} (le : n ≤ 58720256) {z : Cell} (west : z.1 ≤ -169) (north : 90 ≤ z.2) :
    Itinerary.rank path z n = if z = (-169,90) ∧ 58337301 < n then 1 else 0 :=
  quadrant_rank once hit le west north

theorem phase {n : Nat} (le : n ≤ 58720256) {z : Cell} (west : z.1 ≤ -169) (north : 90 ≤ z.2) :
    (walk w blank n).symbols z = if z = (-169,90) ∧ 58337301 < n then 1 else 0 :=
  quadrant_phase once hit le west north

theorem guarded : Guarded allow grid w initial at58720256 58720256 := by
  refine ⟨replay,?_⟩
  rw [SparseReplay.start]
  intro i hi
  change allow (path i) = true
  apply decide_eq_true
  by_cases inNW : (path i).1 ≤ -169 ∧ 90 ≤ (path i).2
  · exact Or.inr (Or.inr ((sampled _).mp ((sample_iff hi).mpr ((once i hi).mp inNW))))
  omega

theorem clear : Clear saved := fun _ off => guarded.blank_off off

theorem growth {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 58720256) : GainFour.Fits w p.target n ↔ Needs p n :=
  fits original le checked53490032.reaches replay

theorem accepted {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 58720256) (k : Nat) :
    (∃ b, GuardedReplay.loop allow { p.target with bits := k } w n
      (MovingReplay.Cursor.start initial) = some b) ↔ Needs p n ∧ GainEight.Thresholds k n := by
  rw [GainForty.Guard.success_iff,SparseReplay.start]
  refine and_congr (growth original le) ?_
  rw [← GainEight.budget k n]
  exact ⟨And.left,fun ok => ⟨ok,fun i hi => guarded.from_blank.2 i (by omega)⟩⟩

theorem full {p : Continue.Padding} (original : p.source = GainFour.LLRRLLR.grid0) (k : Nat) :
    (∃ b, GuardedReplay.loop allow { p.target with bits := k } w 58720256
      (MovingReplay.Cursor.start initial) = some b) ↔
    6 ≤ p.left ∧ 6 ≤ p.right ∧ 6 ≤ p.below ∧ 6 ≤ p.above ∧ 3 ≤ k := by
  rw [accepted original (Nat.le_refl _),Needs,GainForty.Needs,GainThirtyTwo.Needs,
      GainTwentyFour.Needs,GainSixteen.Needs,GainEight.Needs,GainFour.Needs,GainEight.Thresholds]
  omega

/-- No choice of frozen stage guard can cover the first 58,337,310 moves.
The full replay above can still use the original 31-site sample guard. -/
theorem frozen {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 58720256) (k : Nat) :
    (∃ j b, GuardedReplay.loop (permitted j) { p.target with bits := k } w n
      (MovingReplay.Cursor.start initial) = some b) ↔
    Needs p n ∧ GainEight.Thresholds k n ∧ n ≤ 58337309 := by
  rw [← constant_cutoff]
  constructor
  · rintro ⟨j,ok⟩
    rw [GainForty.Guard.success_iff,SparseReplay.start] at ok
    exact ⟨(growth original le).mp ok.1,(GainEight.budget k n).mp ok.2.1,
      j,(permission le coverage once).mp ok.2.2⟩
  rintro ⟨space,room,j,ok⟩
  refine ⟨j,?_⟩
  rw [GainForty.Guard.success_iff,SparseReplay.start]
  exact ⟨(growth original le).mpr space,(GainEight.budget k n).mpr room,
    (permission le coverage once).mpr ok⟩

/-- Equality to the previous full target 147 moves before the entrance. -/
def Bridge : Prop := walk w saved 21948672 = decode GainOnly.pad.target GainOnly.late

theorem bridge_iff : GainFortyEight.Bridge ↔ Bridge :=
  GainFour.residual_iff (n := 8388608) GainFortyEight.replay.from_blank.1
    endpoint (decode GainOnly.pad.target GainOnly.late) 21948672

theorem verified (rest : Bridge) : Short62.Proved GainOnly.claim :=
  GainFortyEight.verified (bridge_iff.mpr rest)

def MaskedBridge : Prop :=
  ∃ s, walk w saved 21948819 = decode destination s ∧ acceptsAll s = true

theorem masked_iff : MaskedBridge ↔
    Supported 80669075 ∧ Arrival 80669075 ∧ Short62.Proved GainOnly.claim := by
  unfold MaskedBridge
  rw [← replay.resume 21948819]
  exact terminal_iff (i := 80669023)

theorem bridge_implies_masked (rest : Bridge) : MaskedBridge :=
  masked_iff.mpr (GainFortyEight.masked_iff.mp (GainFortyEight.bridge_implies_masked (bridge_iff.mpr rest)))

abbrev approach := walk w saved 21948757

theorem approach_eq : GainSixteen.Ray.state 80669013 = approach :=
  replay.resume 21948757

/-- The 37-cell approach test, conditional on the remaining path. -/
def PartialBridge : Prop :=
  Permitted saved 21948757 ∧ (GainThirtyTwo.Projection.view approach).accepts = true

theorem remaining : Permitted saved 21948757 ↔ Permitted blank 80669013 :=
  GainThirtyTwo.Projection.permitted_tail (by decide : 58720256+21948757 = 80669013)
    endpoint guarded.from_blank.2

theorem partial_iff : GainFortyEight.PartialBridge ↔ PartialBridge := by
  refine and_congr (GainFortyEight.remaining.trans remaining.symm) ?_
  rw [← GainFortyEight.approach_eq,← approach_eq]

/-- The current lone nonzero sample digit must advance five steps modulo seven.
At least 91 departures on the 37 probe cells are required in total. -/
theorem remaining_visits (rest : PartialBridge) :
    visits 21948757 (-169,90) % 7 = 5 ∧
    79 ≤ (sample.map (visits 21948757)).sum ∧ 12 ≤ (stripe.map (visits 21948757)).sum ∧
    91 ≤ (tests.map (visits 21948757)).sum :=
  visits_needed (GainThirtyTwo.Projection.valid_at endpoint) rest.2

theorem by_partial (rest : PartialBridge) : Arrival 80669075 ∧ Short62.Proved GainOnly.claim :=
  GainFortyEight.by_partial (partial_iff.mpr rest)

theorem terminal_exact {f : Replay.Frame} {a : Snapshot}
    (one : GainThirtyTwo.Projection.Single f) (width : f.bits = 3)
    (eq : saved = decode f a) :
    GainForty.Relocate.fast f a 21948757 = true ↔ GainEight.Space w f saved 21948757 ∧ PartialBridge := by
  have valid : Valid w saved := GainThirtyTwo.Projection.valid_at endpoint
  rw [eq] at valid
  rw [GainForty.Relocate.fast_exact one width _ _ valid,← eq]
  rfl

end AtlasFrontier.GainFiftySix
