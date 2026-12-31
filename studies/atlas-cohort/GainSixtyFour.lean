import GainSixtyFour.Chain
import GainSixtyFour.Profile
import GainSixtyFour.Layout
import GainSixtyFour.Population
import GainSixtyFour.Threshold
import GainSixtyFour.Continuation

/-! An unconditional prefix from blank. Exactly 124 timed records answer
all northwest queries to the west of the cut, but for any one horizon
fifteen sites suffice. The remaining approach to the highway is conditional. -/
namespace AtlasFrontier.GainSixtyFour
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open LLRRLLR LastFailure.LLRRLLR GainTwentyFour GainTwentyFour.Columns
open GainForty.Records
open GainSixteen (destination acceptsAll Supported terminal_iff)
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] walk

theorem replay : Segment grid w initial at67108864 67108864 :=
  checked67108864.reaches

theorem endpoint : walk w blank 67108864 = saved := replay.from_blank.1

theorem pose : path 67108864 = (34,-50) ∧ (walk w blank 67108864).heading = .south := by
  unfold path pos
  rw [endpoint]
  decide +kernel

theorem coverage : Cover path 67108864 (-169) ledger := checked67108864.finish first

theorem quadrants : Exact path 67108864 (-169) ledger := coverage.exact_log

theorem records (i : Nat) :
    (i,path i) ∈ ledger ↔ i < 67108864 ∧ (path i).1 ≤ -169 ∧ ¬ Hits path i (path i) :=
  coverage.record_iff first i

/-- Even a log with artificial times or sites needs all 124 actual records. -/
theorem minimal {ys : Log} (ok : Exact path 67108864 (-169) ys) :
    ledger ⊆ ys ∧ 124 ≤ ys.length := by
  have sub := coverage.necessary first ok
  exact ⟨sub,counts.1 ▸ counts.2.1.length_le_of_subset sub⟩

/-- Recalculate the minimum for just one prefix. -/
theorem fixed {n : Nat} (le : n ≤ 67108864) :
    Fixed path n (-169) (profile ledger n) ∧ (profile ledger n).length ≤ 15 := by
  have h := check.fixed profile_check quadrants le
  exact ⟨h,(check.forced profile_check quadrants le h).2.2⟩

theorem forced {n : Nat} (le : n ≤ 67108864) {ys : List Cell} (ok : Fixed path n (-169) ys) :
    profile ledger n ⊆ ys ∧ (profile ledger n).length ≤ ys.length := by
  have h := check.forced profile_check quadrants le ok
  exact ⟨h.1,h.2.1⟩

/-- The maximum single-prefix size lasts only 43,053 moves. -/
theorem fifteen_required {n : Nat} (le : n ≤ 67108864) :
    (∀ ys, Fixed path n (-169) ys → 15 ≤ ys.length) ↔ 64517815 < n ∧ n ≤ 64560868 := by
  rw [← fifteen_iff]
  constructor
  · exact fun all => Nat.le_antisymm (fixed le).2 (all _ (fixed le).1)
  intro size ys ok
  exact size ▸ (forced le ok).2

theorem final_profile {n : Nat} (late : 64561057 < n) (le : n ≤ 67108864) :
    Fixed path n (-169) final ∧ ∀ ys, Fixed path n (-169) ys → final ⊆ ys ∧ 13 ≤ ys.length := by
  refine ⟨final_eq late ▸ (fixed le).1,?_⟩
  intro ys ok
  have h := forced le ok
  rw [final_eq late] at h
  exact h

theorem first_exit :
    (∀ i, i < 64579486 → grid0.Inside (path i)) ∧ path 64579486 = (43,-193) ∧
    (walk w blank 64579486).heading = .south ∧ ¬ grid0.Inside (path 64579486) :=
  exit checked64579486.reaches

/-- The original cut excludes new visits to all test sites until the
south exit. State transport preserves the landing before the next move. -/
theorem before_exit : Guarded dry grid0 w at58720256 at64579486 5859230 :=
  (Guarded.append (Guarded.append (Guarded.append (Guarded.append (Guarded.append (restricted stage62909445)
            (restricted stage62909459))
          (Guarded.append (restricted stage62909481)
            (restricted stage62909487)))
        (Guarded.append (Guarded.append (restricted stage62909493)
            (restricted stage62909507))
          (Guarded.append (restricted stage62909589)
            (Guarded.append (restricted stage62909603)
              (restricted stage64434672)))))
      (Guarded.append (Guarded.append (Guarded.append (restricted stage64434673)
            (restricted stage64434866))
          (Guarded.append (restricted stage64434867)
            (Guarded.append (restricted stage64434948)
              (restricted stage64434949))))
        (Guarded.append (Guarded.append (restricted stage64434987)
            (restricted stage64482747))
          (Guarded.append (restricted stage64482753)
            (Guarded.append (restricted stage64482759)
              (restricted stage64482765))))))
    (Guarded.append (Guarded.append (Guarded.append (Guarded.append (restricted stage64482779)
            (restricted stage64483273))
          (Guarded.append (restricted stage64517499)
            (Guarded.append (restricted stage64517815)
              (restricted stage64560801))))
        (Guarded.append (Guarded.append (restricted stage64560819)
            (restricted stage64560868))
          (Guarded.append (restricted stage64560869)
            (Guarded.append (restricted stage64560890)
              (restricted stage64560891)))))
      (Guarded.append (Guarded.append (Guarded.append (restricted stage64560901)
            (restricted stage64560954))
          (Guarded.append (restricted stage64560955)
            (Guarded.append (restricted stage64561021)
              (restricted stage64561024))))
        (Guarded.append (Guarded.append (restricted stage64561025)
            (restricted stage64561038))
          (Guarded.append (restricted stage64561039)
            (Guarded.append (restricted stage64561057)
              (restricted stage64579486)))))))

theorem quiet : Quiet := by
  intro i left right
  by_cases early : i < 64579486
  · exact from_segment checked58720256.reaches before_exit i left early
  exact from_segment expanded.reaches (restricted stage67108864) i (by omega) right

theorem once {i : Nat} (lt : i < 67108864) :
    ((path i).1 ≤ -169 ∧ 90 ≤ (path i).2 ↔ i = 58337301) :=
  once_of_quiet quiet lt

theorem sample_iff {i : Nat} (lt : i < 67108864) : path i ∈ sample ↔ i = 58337301 := by
  by_cases old : i < 58720256
  · exact GainFiftySix.sample_iff old
  constructor
  · intro mem
    exact False.elim ((safe (quiet i (by omega) lt)).1 (List.mem_append.mpr (Or.inl mem)))
  omega

theorem probe_history {k : Nat} (le : k ≤ 8388608) {z : Cell} (mem : z ∈ tests) :
    (walk w blank (58720256+k)).symbols z = GainFiftySix.offset z :=
  stable quiet le mem

theorem guarded : Guarded allow grid w initial at67108864 67108864 :=
  all_guarded quiet replay

theorem clear : Clear saved := fun _ off => guarded.blank_off off

theorem growth {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 67108864) : GainFour.Fits w p.target n ↔ Needs p n :=
  fits original le checked64579486.reaches replay

theorem accepted {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 67108864) (k : Nat) :
    (∃ b, GuardedReplay.loop allow { p.target with bits := k } w n
      (MovingReplay.Cursor.start initial) = some b) ↔ Needs p n ∧ GainEight.Thresholds k n := by
  rw [GainForty.Guard.success_iff,SparseReplay.start]
  refine and_congr (growth original le) ?_
  rw [← GainEight.budget k n]
  exact ⟨And.left,fun ok => ⟨ok,fun i hi => guarded.from_blank.2 i (by omega)⟩⟩

theorem full {p : Continue.Padding} (original : p.source = GainFour.LLRRLLR.grid0) (k : Nat) :
    (∃ b, GuardedReplay.loop allow { p.target with bits := k } w 67108864
      (MovingReplay.Cursor.start initial) = some b) ↔
    6 ≤ p.left ∧ 6 ≤ p.right ∧ 7 ≤ p.below ∧ 6 ≤ p.above ∧ 3 ≤ k := by
  rw [accepted original (Nat.le_refl _),Needs,GainFiftySix.Needs,GainForty.Needs,GainThirtyTwo.Needs,
      GainTwentyFour.Needs,GainSixteen.Needs,GainEight.Needs,GainFour.Needs,GainEight.Thresholds]
  omega

/-- Equality to the previous full target 147 moves before the entrance. -/
def Bridge : Prop := walk w saved 13560064 = decode GainOnly.pad.target GainOnly.late

theorem bridge_iff : GainFiftySix.Bridge ↔ Bridge :=
  GainFour.residual_iff (n := 8388608) GainFiftySix.replay.from_blank.1
    endpoint (decode GainOnly.pad.target GainOnly.late) 13560064

theorem verified (rest : Bridge) : Short62.Proved GainOnly.claim :=
  GainFiftySix.verified (bridge_iff.mpr rest)

def MaskedBridge : Prop :=
  ∃ s, walk w saved 13560211 = decode destination s ∧ acceptsAll s = true

theorem masked_iff : MaskedBridge ↔
    Supported 80669075 ∧ Arrival 80669075 ∧ Short62.Proved GainOnly.claim := by
  unfold MaskedBridge
  rw [← replay.resume 13560211]
  exact terminal_iff (i := 80669023)

theorem bridge_implies_masked (rest : Bridge) : MaskedBridge :=
  masked_iff.mpr (GainFiftySix.masked_iff.mp (GainFiftySix.bridge_implies_masked (bridge_iff.mpr rest)))

abbrev approach := walk w saved 13560149

theorem approach_eq : GainSixteen.Ray.state 80669013 = approach :=
  replay.resume 13560149

/-- The 37-cell approach test, conditional on the remaining path. -/
def PartialBridge : Prop :=
  Permitted saved 13560149 ∧ (GainThirtyTwo.Projection.view approach).accepts = true

theorem remaining : Permitted saved 13560149 ↔ Permitted blank 80669013 :=
  GainThirtyTwo.Projection.permitted_tail (by decide : 67108864+13560149 = 80669013)
    endpoint guarded.from_blank.2

theorem partial_iff : GainFiftySix.PartialBridge ↔ PartialBridge := by
  refine and_congr (GainFiftySix.remaining.trans remaining.symm) ?_
  rw [← GainFiftySix.approach_eq,← approach_eq]

/-- The phase-only bound was 91. Across six disjoint neighbour groups,
the geometry forces at least 42 more departures. -/
theorem remaining_visits (rest : PartialBridge) :
    visits 13560149 (-169,90) % 7 = 5 ∧
    121 ≤ (sample.map (visits 13560149)).sum ∧ 12 ≤ (stripe.map (visits 13560149)).sum ∧
    133 ≤ (tests.map (visits 13560149)).sum :=
  moves_needed endpoint quiet rest.1 rest.2

theorem by_partial (rest : PartialBridge) : Arrival 80669075 ∧ Short62.Proved GainOnly.claim :=
  GainFiftySix.by_partial (partial_iff.mpr rest)

theorem terminal_exact {f : Replay.Frame} {a : Snapshot}
    (one : GainThirtyTwo.Projection.Single f) (width : f.bits = 3)
    (eq : saved = decode f a) :
    GainForty.Relocate.fast f a 13560149 = true ↔ GainEight.Space w f saved 13560149 ∧ PartialBridge := by
  have valid : Valid w saved := GainThirtyTwo.Projection.valid_at endpoint
  rw [eq] at valid
  rw [GainForty.Relocate.fast_exact one width _ _ valid,← eq]
  rfl

end AtlasFrontier.GainSixtyFour
