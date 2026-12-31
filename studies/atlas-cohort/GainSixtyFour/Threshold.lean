import GainSixtyFour.Eligibility

/-! Exact departure bounds on the original tile grid. -/
namespace AtlasFrontier.GainSixtyFour
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR
open GainTwentyFour.Columns (w)
set_option autoImplicit false
attribute [local irreducible] walk

abbrev path := pos w blank

/-- The 25th tile expansion is due on departure from (43,-193). -/
def Needs (p : Continue.Padding) (n : Nat) :=
  GainFiftySix.Needs p n ∧ (64579486 < n → 7 ≤ p.below)

theorem exit (prior : Segment grid0 w initial at64579486 64579486) :
    (∀ i, i < 64579486 → grid0.Inside (path i)) ∧ path 64579486 = (43,-193) ∧
    (walk w blank 64579486).heading = .south ∧ ¬ grid0.Inside (path 64579486) := by
  refine ⟨prior.from_blank.2, ?_⟩
  unfold path pos
  rw [prior.from_blank.1]
  decide +kernel

theorem fits {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 67108864) (prior : Segment grid0 w initial at64579486 64579486)
    (seg : Segment grid w initial at67108864 67108864) :
    GainFour.Fits w p.target n ↔ Needs p n := by
  by_cases early : n ≤ 58720256
  · rw [Needs,GainFiftySix.growth original early]
    exact ⟨fun h => ⟨h,by omega⟩,And.left⟩
  have prev := GainFiftySix.growth original (Nat.le_refl 58720256)
  change p.source = (⟨-88,-96,192,192,4⟩ : Replay.Frame) at original
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at original
  constructor
  · intro ok
    refine ⟨?_,fun late => ?_⟩
    · have forced := prev.mp (fun i hi => ok i (by omega))
      unfold GainFiftySix.Needs GainForty.Needs GainThirtyTwo.Needs GainTwentyFour.Needs GainSixteen.Needs
        GainEight.Needs GainFour.Needs at forced ⊢
      omega
    have h := GainFour.landing (exit prior).2.1 ok late
    simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.height] at h
    omega
  rintro ⟨needed,south⟩
  unfold GainFiftySix.Needs GainForty.Needs GainThirtyTwo.Needs GainTwentyFour.Needs GainSixteen.Needs
    GainEight.Needs GainFour.Needs at needed
  by_cases before : n ≤ 64579486
  · apply GainFour.covers prior before
    simp only [Octa.Repack.contains,grid0,pad,Continue.Padding.source,
      Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
    omega
  apply GainFour.covers seg le
  simp only [Octa.Repack.contains,grid,pad,
    Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
  omega

end AtlasFrontier.GainSixtyFour
