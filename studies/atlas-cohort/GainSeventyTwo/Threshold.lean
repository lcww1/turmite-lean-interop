import GainSeventyTwo.Eligibility

/-! Exact departure bounds on the original tile grid. -/
namespace AtlasFrontier.GainSeventyTwo
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR
open GainTwentyFour.Columns (w)
set_option autoImplicit false
attribute [local irreducible] walk

abbrev path := pos w blank

/-- The 26th tile expansion is due on departure from (-185,38). -/
def Needs (p : Continue.Padding) (n : Nat) :=
  GainSixtyFour.Needs p n ∧ (71175133 < n → 7 ≤ p.left)

theorem exit (prior : Segment grid0 w initial at71175133 71175133) :
    (∀ i, i < 71175133 → grid0.Inside (path i)) ∧ path 71175133 = (-185,38) ∧
    (walk w blank 71175133).heading = .west ∧ ¬ grid0.Inside (path 71175133) := by
  refine ⟨prior.from_blank.2, ?_⟩
  unfold path pos
  rw [prior.from_blank.1]
  decide +kernel

theorem fits {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 75497472) (prior : Segment grid0 w initial at71175133 71175133)
    (seg : Segment grid w initial at75497472 75497472) :
    GainFour.Fits w p.target n ↔ Needs p n := by
  by_cases early : n ≤ 67108864
  · rw [Needs,GainSixtyFour.growth original early]
    exact ⟨fun h => ⟨h,by omega⟩,And.left⟩
  have prev := GainSixtyFour.growth original (Nat.le_refl 67108864)
  change p.source = (⟨-88,-96,192,192,4⟩ : Replay.Frame) at original
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at original
  constructor
  · intro ok
    refine ⟨?_,fun late => ?_⟩
    · have forced := prev.mp (fun i hi => ok i (by omega))
      unfold GainSixtyFour.Needs GainFiftySix.Needs GainForty.Needs GainThirtyTwo.Needs GainTwentyFour.Needs GainSixteen.Needs
        GainEight.Needs GainFour.Needs at forced ⊢
      omega
    have h := GainFour.landing (exit prior).2.1 ok late
    simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.height] at h
    omega
  rintro ⟨needed,west⟩
  unfold GainSixtyFour.Needs GainFiftySix.Needs GainForty.Needs GainThirtyTwo.Needs GainTwentyFour.Needs GainSixteen.Needs
    GainEight.Needs GainFour.Needs at needed
  by_cases before : n ≤ 71175133
  · apply GainFour.covers prior before
    simp only [Octa.Repack.contains,grid0,pad,Continue.Padding.source,
      Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
    omega
  apply GainFour.covers seg le
  simp only [Octa.Repack.contains,grid,pad,
    Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
  omega

end AtlasFrontier.GainSeventyTwo
