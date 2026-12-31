import GainFortyEight.Chain
import GainFortyEight.Profile
import GainFortyEight.Layout
import GainFortyEight.Population
import GainFortyEight.Threshold
import GainForty

/-! An unconditional prefix from blank. Exactly 55 timed records answer
all northwest queries to the west of the cut, but for any one horizon
nine sites suffice. The remaining approach to the highway is conditional. -/
namespace AtlasFrontier.GainFortyEight
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open LLRRLLR LastFailure.LLRRLLR GainTwentyFour GainTwentyFour.Columns
open GainForty.Records
open GainSixteen (destination acceptsAll Supported terminal_iff)
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] walk

abbrev path := pos w blank

theorem replay : Segment grid w initial at50331648 50331648 :=
  checked50331648.reaches

theorem endpoint : walk w blank 50331648 = saved := replay.from_blank.1

theorem pose : path 50331648 = (16,12) ∧ (walk w blank 50331648).heading = .south := by
  unfold path pos
  rw [endpoint]
  decide +kernel

theorem coverage : Cover path 50331648 (-169) ledger := checked50331648.finish first

theorem quadrants : Exact path 50331648 (-169) ledger := coverage.exact_log

theorem records (i : Nat) :
    (i,path i) ∈ ledger ↔ i < 50331648 ∧ (path i).1 ≤ -169 ∧ ¬ Hits path i (path i) :=
  coverage.record_iff first i

/-- Even a log with artificial times or sites needs all 55 actual records. -/
theorem minimal {ys : Log} (ok : Exact path 50331648 (-169) ys) :
    ledger ⊆ ys ∧ 55 ≤ ys.length := by
  have sub := coverage.necessary first ok
  exact ⟨sub,counts.1 ▸ counts.2.1.length_le_of_subset sub⟩

/-- Recalculate the minimum for just one prefix. -/
theorem fixed {n : Nat} (le : n ≤ 50331648) :
    Fixed path n (-169) (profile ledger n) ∧ (profile ledger n).length ≤ 9 := by
  have h := check.fixed profile_check quadrants le
  exact ⟨h,(check.forced profile_check quadrants le h).2.2⟩

theorem forced {n : Nat} (le : n ≤ 50331648) {ys : List Cell} (ok : Fixed path n (-169) ys) :
    profile ledger n ⊆ ys ∧ (profile ledger n).length ≤ ys.length := by
  have h := check.forced profile_check quadrants le ok
  exact ⟨h.1,h.2.1⟩

/-- Exactly three windows demand nine sites. The intervals have open
left ends because the head is counted only when it departs. -/
theorem nine_required {n : Nat} (le : n ≤ 50331648) :
    (∀ ys, Fixed path n (-169) ys → 9 ≤ ys.length) ↔
    (43159975 < n ∧ n ≤ 43160048) ∨ (43190819 < n ∧ n ≤ 43190845) ∨ 43190867 < n := by
  rw [← nine_iff]
  constructor
  · exact fun all => Nat.le_antisymm (fixed le).2 (all _ (fixed le).1)
  intro size ys ok
  exact size ▸ (forced le ok).2

theorem final_profile {n : Nat} (late : 43190867 < n) (le : n ≤ 50331648) :
    Fixed path n (-169) final ∧ ∀ ys, Fixed path n (-169) ys → final ⊆ ys ∧ 9 ≤ ys.length := by
  refine ⟨final_eq late ▸ (fixed le).1,?_⟩
  intro ys ok
  have h := forced le ok
  rw [final_eq late] at h
  exact h

/-- No point further north occurs in the western half-plane. -/
theorem height {i : Nat} (lt : i < 50331648) (west : (path i).1 ≤ -169) : (path i).2 ≤ 84 := by
  obtain ⟨e,mem,_,_,up⟩ := coverage.covers i lt west
  exact Int.le_trans up (upper mem)

theorem sharp : path 43190477 = (-169,84) ∧ ¬ Hits path 43190477 (-169,84) := by
  have mem : (43190477,(-169,84)) ∈ ledger := by decide +kernel
  have eq : path 43190477 = (-169,84) := coverage.occurs _ mem
  have no := (records 43190477).mp (by rw [eq]; exact mem)
  exact ⟨eq,eq ▸ no.2.2⟩

theorem unmarked {n : Nat} (le : n ≤ 50331648) {z : Cell} (x : z.1 ≤ -169) (y : 85 ≤ z.2) :
    (walk w blank n).symbols z = 0 := by
  let allowNW := fun a : Cell => decide (-169 < a.1 ∨ a.2 ≤ 84)
  have inside : ∀ i, i < n → allowNW (path i) = true := by
    intro i hi
    by_cases west : (path i).1 ≤ -169
    · exact decide_eq_true (Or.inr (height (by omega) west))
    exact decide_eq_true (Or.inl (by omega))
  have off : allowNW z = false := by
    simp only [allowNW,decide_eq_false_iff_not]
    omega
  exact GuardedReplay.untouched inside off

theorem guarded : Guarded allow grid w initial at50331648 50331648 := by
  refine ⟨replay,?_⟩
  rw [SparseReplay.start]
  intro i hi
  change allow (path i) = true
  apply decide_eq_true
  by_cases west : (path i).1 ≤ -169
  · have := height hi west
    exact Or.inr (Or.inl (by omega))
  exact Or.inl (by omega)

theorem clear : Clear saved := fun _ off => guarded.blank_off off

/-- The original grid has required no further expansion. The replay
guard is valid exactly when its cutoff includes all earlier records. -/
theorem guarded_growth {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 50331648) (k j : Nat) :
    (∃ b, GuardedReplay.loop (permitted j) { p.target with bits := k } w n
      (MovingReplay.Cursor.start initial) = some b) ↔
    GainForty.Needs p n ∧ GainEight.Thresholds k n ∧ Current ledger j n := by
  rw [GainForty.Guard.success_iff,SparseReplay.start]
  exact and_congr (fits original le replay) (and_congr (GainEight.budget k n) (permission le coverage))

theorem full {p : Continue.Padding} (original : p.source = GainFour.LLRRLLR.grid0) (k j : Nat) :
    (∃ b, GuardedReplay.loop (permitted j) { p.target with bits := k } w 50331648
      (MovingReplay.Cursor.start initial) = some b) ↔
    6 ≤ p.left ∧ 6 ≤ p.right ∧ 6 ≤ p.below ∧ 5 ≤ p.above ∧ 3 ≤ k ∧ 43190867 ≤ j := by
  rw [guarded_growth original (Nat.le_refl _),current_final,GainForty.Needs,GainThirtyTwo.Needs,
      GainTwentyFour.Needs,GainSixteen.Needs,GainEight.Needs,GainFour.Needs,GainEight.Thresholds]
  omega

/-- Equality to the previous full target 147 moves before the entrance. -/
def Bridge : Prop := walk w saved 30337280 = decode GainOnly.pad.target GainOnly.late

theorem bridge_iff : GainForty.Bridge ↔ Bridge :=
  GainFour.residual_iff (n := 8257536) GainForty.common_replay.from_blank.1
    endpoint (decode GainOnly.pad.target GainOnly.late) 30337280

theorem verified (rest : Bridge) : Short62.Proved GainOnly.claim :=
  GainForty.verified (bridge_iff.mpr rest)

def MaskedBridge : Prop :=
  ∃ s, walk w saved 30337427 = decode destination s ∧ acceptsAll s = true

theorem masked_iff : MaskedBridge ↔
    Supported 80669075 ∧ Arrival 80669075 ∧ Short62.Proved GainOnly.claim := by
  unfold MaskedBridge
  rw [← replay.resume 30337427]
  exact terminal_iff (i := 80669023)

theorem bridge_implies_masked (rest : Bridge) : MaskedBridge :=
  masked_iff.mpr (GainForty.masked_iff.mp (GainForty.bridge_implies_masked (bridge_iff.mpr rest)))

abbrev approach := walk w saved 30337365

theorem approach_eq : GainSixteen.Ray.state 80669013 = approach :=
  replay.resume 30337365

/-- The 37-cell approach test, conditional on the remaining path. -/
def PartialBridge : Prop :=
  Permitted saved 30337365 ∧ (GainThirtyTwo.Projection.view approach).accepts = true

theorem remaining : Permitted saved 30337365 ↔ Permitted blank 80669013 :=
  GainThirtyTwo.Projection.permitted_tail (by decide : 50331648+30337365 = 80669013)
    endpoint guarded.from_blank.2

theorem partial_iff : GainForty.PartialBridge ↔ PartialBridge := by
  refine and_congr (GainForty.remaining.trans remaining.symm) ?_
  rw [← GainForty.approach_eq,← approach_eq]

theorem by_partial (rest : PartialBridge) : Arrival 80669075 ∧ Short62.Proved GainOnly.claim :=
  GainForty.by_partial (partial_iff.mpr rest)

theorem terminal_exact {f : Replay.Frame} {a : Snapshot}
    (one : GainThirtyTwo.Projection.Single f) (width : f.bits = 3)
    (eq : saved = decode f a) :
    GainForty.Relocate.fast f a 30337365 = true ↔ GainEight.Space w f saved 30337365 ∧ PartialBridge := by
  have valid : Valid w saved := GainThirtyTwo.Projection.valid_at endpoint
  rw [eq] at valid
  rw [GainForty.Relocate.fast_exact one width _ _ valid,← eq]
  rfl

end AtlasFrontier.GainFortyEight
