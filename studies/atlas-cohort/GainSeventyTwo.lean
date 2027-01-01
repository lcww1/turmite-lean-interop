import GainSeventyTwo.Chain
import GainSeventyTwo.Profile
import GainSeventyTwo.History
import GainSeventyTwo.Layout
import GainSeventyTwo.Population
import GainSeventyTwo.Threshold
import GainSeventyTwo.Continuation

/-! An unconditional prefix from blank. Exactly 192 timed records answer
all northwest queries to the west of the cut, but for any one horizon
eighteen sites suffice. The remaining approach to the highway is conditional. -/
namespace AtlasFrontier.GainSeventyTwo
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open LLRRLLR LastFailure.LLRRLLR GainTwentyFour GainTwentyFour.Columns
open GainForty.Records
open GainSixteen (destination acceptsAll Supported terminal_iff)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
attribute [local irreducible] walk

theorem replay : Segment grid w initial at75497472 75497472 :=
  checked75497472.scan.reaches

theorem endpoint : walk w blank 75497472 = saved := replay.from_blank.1

theorem pose : path 75497472 = (2,-18) ∧ (walk w blank 75497472).heading = .south := by
  unfold path pos
  rw [endpoint]
  decide +kernel

theorem coverage : Cover path 75497472 (-169) ledger := checked75497472.scan.finish first

theorem quadrants : Exact path 75497472 (-169) ledger := coverage.exact_log

theorem records (i : Nat) :
    (i,path i) ∈ ledger ↔ i < 75497472 ∧ (path i).1 ≤ -169 ∧ ¬ Hits path i (path i) :=
  coverage.record_iff first i

/-- Even a log with artificial times or sites needs all 192 actual records. -/
theorem minimal {ys : Log} (ok : Exact path 75497472 (-169) ys) :
    ledger ⊆ ys ∧ 192 ≤ ys.length := by
  have sub := coverage.necessary first ok
  exact ⟨sub,counts.1 ▸ counts.2.1.length_le_of_subset sub⟩

/-- Recalculate the minimum for just one prefix. -/
theorem fixed {n : Nat} (le : n ≤ 75497472) :
    Fixed path n (-169) (profile ledger n) ∧ (profile ledger n).length ≤ 18 := by
  have h := check.fixed profile_check quadrants le
  exact ⟨h,(check.forced profile_check quadrants le h).2.2⟩

theorem forced {n : Nat} (le : n ≤ 75497472) {ys : List Cell} (ok : Fixed path n (-169) ys) :
    profile ledger n ⊆ ys ∧ (profile ledger n).length ≤ ys.length := by
  have h := check.forced profile_check quadrants le ok
  exact ⟨h.1,h.2.1⟩

/-- The maximum single-prefix size lasts only 78,547 moves. -/
theorem eighteen_required {n : Nat} (le : n ≤ 75497472) :
    (∀ ys, Fixed path n (-169) ys → 18 ≤ ys.length) ↔ 71252643 < n ∧ n ≤ 71331190 := by
  rw [← eighteen_iff]
  constructor
  · exact fun all => Nat.le_antisymm (fixed le).2 (all _ (fixed le).1)
  intro size ys ok
  exact size ▸ (forced le ok).2

theorem final_profile {n : Nat} (late : 71479979 < n) (le : n ≤ 75497472) :
    Fixed path n (-169) final ∧ ∀ ys, Fixed path n (-169) ys → final ⊆ ys ∧ 14 ≤ ys.length := by
  refine ⟨final_eq late ▸ (fixed le).1,?_⟩
  intro ys ok
  have h := forced le ok
  rw [final_eq late] at h
  exact h

theorem first_exit :
    (∀ i, i < 71175133 → grid0.Inside (path i)) ∧ path 71175133 = (-185,38) ∧
    (walk w blank 71175133).heading = .west ∧ ¬ grid0.Inside (path 71175133) :=
  exit checked71175133.scan.reaches

/-- Exact time and cell for every northwestern departure in the
watched quadrant, including visits concealed by dominance. -/
theorem northwest {i : Nat} (lt : i < 75497472) {z : Cell}
    (west : z.1 ≤ -169) (north : 90 ≤ z.2) :
    path i = z ↔ (i,z) ∈ touches :=
  checked75497472.history i lt z (Or.inl ⟨west,north⟩)

theorem probes {i : Nat} (lt : i < 75497472) {z : Cell} (mem : z ∈ tests) :
    path i = z ↔ (i,z) ∈ touches :=
  exact_departures checked75497472 lt mem

theorem ranks {n : Nat} (le : n ≤ 75497472) {z : Cell} (mem : z ∈ tests) :
    Itinerary.rank path z n = tally touches n z :=
  tally_rank unique.1 (fun _ lt => probes lt mem) le

theorem phases {n : Nat} (le : n ≤ 75497472) {z : Cell} (mem : z ∈ tests) :
    (walk w blank n).symbols z = tally touches n z % 7 := by
  change ink w blank n z = _
  rw [Itinerary.ink_rank (X := path) (valid_blank w) (fun _ _ => rfl),ranks le mem]
  simp only [blank,Nat.zero_add]
  rfl

theorem first_return :
    path 71220625 = (-169,90) ∧
    (∀ i, 58337301 < i → i < 71220625 → path i ∉ tests) ∧
    (71220625,(-169,90)) ∉ ledger := by
  refine ⟨(probes (by decide) (by decide +kernel)).mpr (by decide +kernel),?_,by decide +kernel⟩
  intro i low high mem
  have e := (probes (i := i) (by omega) mem).mp rfl
  have gap : touches.all (fun a => decide (58337301 < a.1 → 71220625 ≤ a.1)) = true :=
    by decide +kernel
  exact Nat.not_le_of_gt high ((of_decide_eq_true (List.all_eq_true.mp gap _ e)) low)

theorem sample_total :
    (tests.map fun z => Itinerary.rank path z 75497472).sum = 37 := by
  have same : (tests.map fun z => Itinerary.rank path z 75497472) =
      tests.map (tally touches 75497472) :=
    List.map_congr_left (fun z mem => ranks (Nat.le_refl _) mem)
  rw [same,summaries.1]

/-- These are precisely the probes whose phase hides a positive
multiple of the word length. Each has exactly seven departures. -/
theorem hidden {z : Cell} (mem : z ∈ tests) :
    (0 < Itinerary.rank path z 75497472 ∧ saved.symbols z = 0) ↔
    ((z = (-170,90) ∨ z = (-169,90)) ∧ Itinerary.rank path z 75497472 = 7) := by
  rw [← endpoint,phases (Nat.le_refl _) mem,ranks (Nat.le_refl _) mem]
  have check : tests.all (fun a => decide (
      (0 < tally touches 75497472 a ∧ tally touches 75497472 a % 7 = 0) ↔
      ((a = (-170,90) ∨ a = (-169,90)) ∧ tally touches 75497472 a = 7))) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check _ mem)

theorem guarded : Guarded allow grid w initial at75497472 75497472 :=
  all_guarded checked75497472

theorem clear : Clear saved := fun _ off => guarded.blank_off off

theorem growth {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 75497472) : GainFour.Fits w p.target n ↔ Needs p n :=
  fits original le checked71175133.scan.reaches replay

theorem accepted {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 75497472) (k : Nat) :
    (∃ b, GuardedReplay.loop allow { p.target with bits := k } w n
      (MovingReplay.Cursor.start initial) = some b) ↔ Needs p n ∧ GainEight.Thresholds k n := by
  rw [GainForty.Guard.success_iff,SparseReplay.start]
  refine and_congr (growth original le) ?_
  rw [← GainEight.budget k n]
  exact ⟨And.left,fun ok => ⟨ok,fun i hi => guarded.from_blank.2 i (by omega)⟩⟩

theorem full {p : Continue.Padding} (original : p.source = GainFour.LLRRLLR.grid0) (k : Nat) :
    (∃ b, GuardedReplay.loop allow { p.target with bits := k } w 75497472
      (MovingReplay.Cursor.start initial) = some b) ↔
    7 ≤ p.left ∧ 6 ≤ p.right ∧ 7 ≤ p.below ∧ 6 ≤ p.above ∧ 3 ≤ k := by
  rw [accepted original (Nat.le_refl _),Needs,GainSixtyFour.Needs,GainFiftySix.Needs,GainForty.Needs,GainThirtyTwo.Needs,
      GainTwentyFour.Needs,GainSixteen.Needs,GainEight.Needs,GainFour.Needs,GainEight.Thresholds]
  omega

/-- Equality to the previous full target 147 moves before the entrance. -/
def Bridge : Prop := walk w saved 5171456 = decode GainOnly.pad.target GainOnly.late

theorem bridge_iff : GainSixtyFour.Bridge ↔ Bridge :=
  GainFour.residual_iff (n := 8388608) GainSixtyFour.replay.from_blank.1
    endpoint (decode GainOnly.pad.target GainOnly.late) 5171456

theorem verified (rest : Bridge) : Short62.Proved GainOnly.claim :=
  GainSixtyFour.verified (bridge_iff.mpr rest)

def MaskedBridge : Prop :=
  ∃ s, walk w saved 5171603 = decode destination s ∧ acceptsAll s = true

theorem masked_iff : MaskedBridge ↔
    Supported 80669075 ∧ Arrival 80669075 ∧ Short62.Proved GainOnly.claim := by
  unfold MaskedBridge
  rw [← replay.resume 5171603]
  exact terminal_iff (i := 80669023)

theorem bridge_implies_masked (rest : Bridge) : MaskedBridge :=
  masked_iff.mpr (GainSixtyFour.masked_iff.mp (GainSixtyFour.bridge_implies_masked (bridge_iff.mpr rest)))

abbrev approach := walk w saved 5171541

theorem approach_eq : GainSixteen.Ray.state 80669013 = approach :=
  replay.resume 5171541

/-- The 37-cell approach test, conditional on the remaining path. -/
def PartialBridge : Prop :=
  Permitted saved 5171541 ∧ (GainThirtyTwo.Projection.view approach).accepts = true

theorem remaining : Permitted saved 5171541 ↔ Permitted blank 80669013 :=
  GainThirtyTwo.Projection.permitted_tail (by decide : 75497472+5171541 = 80669013)
    endpoint guarded.from_blank.2

theorem partial_iff : GainSixtyFour.PartialBridge ↔ PartialBridge := by
  refine and_congr (GainSixtyFour.remaining.trans remaining.symm) ?_
  rw [← GainSixtyFour.approach_eq,← approach_eq]

/-- All 31 fixed phases require another visit, even those with
zero residue. Edge and turn counts force 98 more departures than
the phase-only bound of 90. -/
theorem remaining_visits (rest : PartialBridge) :
    (∀ z ∈ sample, 0 < visits 5171541 z) ∧
    176 ≤ (sample.map (visits 5171541)).sum ∧ 12 ≤ (stripe.map (visits 5171541)).sum ∧
    188 ≤ (tests.map (visits 5171541)).sum :=
  moves_needed (GainThirtyTwo.Projection.valid_at endpoint) rest.1 rest.2

/-- At any total up to the numerical forecast, the approach test
fixes the entire vector of further counts at the 31 fixed probes. -/
theorem fixed_counts (rest : PartialBridge)
    (cap : (tests.map (visits 5171541)).sum ≤ 194) :
    (sample.map (visits 5171541)).sum = 176 ∧
      ∀ z ∈ sample, visits 5171541 z = prediction z :=
  near_minimum (GainThirtyTwo.Projection.valid_at endpoint) rest.1 rest.2 cap

theorem by_partial (rest : PartialBridge) : Arrival 80669075 ∧ Short62.Proved GainOnly.claim :=
  GainSixtyFour.by_partial (partial_iff.mpr rest)

theorem terminal_exact {f : Replay.Frame} {a : Snapshot}
    (one : GainThirtyTwo.Projection.Single f) (width : f.bits = 3)
    (eq : saved = decode f a) :
    GainForty.Relocate.fast f a 5171541 = true ↔ GainEight.Space w f saved 5171541 ∧ PartialBridge := by
  have valid : Valid w saved := GainThirtyTwo.Projection.valid_at endpoint
  rw [eq] at valid
  rw [GainForty.Relocate.fast_exact one width _ _ valid,← eq]
  rfl

end AtlasFrontier.GainSeventyTwo
