import GainFour.Logic
import GainFour.LLRRLLR

/-! For every length in the verified prefix and every choice of tile
margins, characterize when all departures fit the enlarged frame. -/
namespace AtlasFrontier.GainFour
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- A landing on move t forces extra space only when taking move t+1. -/
def Needs (p : Continue.Padding) (n : Nat) :=
  (2617493 < n → 1 ≤ p.left) ∧ (2642843 < n → 1 ≤ p.right) ∧
  (2870122 < n → 1 ≤ p.below) ∧ (3093712 < n → 1 ≤ p.above) ∧
  (4086187 < n → 2 ≤ p.right) ∧ (4167242 < n → 2 ≤ p.below) ∧
  (4180569 < n → 2 ≤ p.left)

/-- The seven landing witnesses give necessary bounds. For sufficiency
use the segment ending at the first crossing on or after n. -/
theorem growth {p : Continue.Padding} {n : Nat} (original : p.source = grid0)
    (le : n ≤ 4194304) : Fits (ant band) p.target n ↔ Needs p n := by
  change p.source = (⟨-88,-96,192,192,4⟩ : Replay.Frame) at original
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at original
  constructor
  · intro fits
    have within {t : Nat} {z : Cell} (e : pos (ant band) blank t = z) (lt : t < n) :
        -88 - 16*(p.left:Int) ≤ z.1 ∧ z.1 < 104 + 16*(p.right:Int) ∧
        -96 - 16*(p.below:Int) ≤ z.2 ∧ z.2 < 96 + 16*(p.above:Int) := by
      have i := landing e fits lt
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.width,
        Continue.Padding.height] at i
      omega
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have e := within first_exit0.2.1 h; simp only at e; omega
    · have e := within first_exit1.2.1 h; simp only at e; omega
    · have e := within first_exit2.2.1 h; simp only at e; omega
    · have e := within first_exit3.2.1 h; simp only at e; omega
    · have e := within first_exit4.2.1 h; simp only at e; omega
    · have e := within first_exit5.2.1 h; simp only at e; omega
    · have e := within first_exit6.2.1 h; simp only at e; omega
  · rintro ⟨l,r,b,t,r',b',l'⟩
    have enough {f : Replay.Frame} {m : Nat} {a : Snapshot}
        (seg : Segment f (ant band) initial a m) (hm : n ≤ m)
        (space : -88 - 16*(p.left:Int) ≤ f.west ∧ f.west + f.width ≤ 104 + 16*(p.right:Int) ∧
          -96 - 16*(p.below:Int) ≤ f.south ∧ f.south + f.height ≤ 96 + 16*(p.above:Int)) :
        Fits (ant band) p.target n := by
      apply covers seg hm
      simp only [Octa.Repack.contains,Continue.Padding.target,Continue.Padding.width,
        Continue.Padding.height]
      omega
    by_cases h0 : n ≤ 2617493
    · apply enough prior0 h0; simp only [grid0,pad0,Continue.Padding.source]; omega
    by_cases h1 : n ≤ 2642843
    · apply enough prior1 h1; simp only [grid1,pad1,Continue.Padding.source]; omega
    by_cases h2 : n ≤ 2870122
    · apply enough prior2 h2; simp only [grid2,pad2,Continue.Padding.source]; omega
    by_cases h3 : n ≤ 3093712
    · apply enough prior3 h3; simp only [grid3,pad3,Continue.Padding.source]; omega
    by_cases h4 : n ≤ 4086187
    · apply enough prior4 h4; simp only [grid4,pad4,Continue.Padding.source]; omega
    by_cases h5 : n ≤ 4167242
    · apply enough prior5 h5; simp only [grid5,pad5,Continue.Padding.source]; omega
    by_cases h6 : n ≤ 4180569
    · apply enough prior6 h6; simp only [grid6,pad6,Continue.Padding.source]; omega
    apply enough replay le
    change -88 - 16*(p.left:Int) ≤ -120 ∧ 136 ≤ 104 + 16*(p.right:Int) ∧
      -96 - 16*(p.below:Int) ≤ -128 ∧ 112 ≤ 96 + 16*(p.above:Int)
    omega
end AtlasFrontier.GainFour
