import GainTwentyFour.Growth
import GainThirtyTwo.LLRRLLR

/-! All twenty-one frame changes on the original tile grid. A landing may
lie outside the current frame until the ant makes the following move. -/
namespace AtlasFrontier.GainThirtyTwo
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR
open GainFour (Fits landing covers)
open GainEight (Thresholds budget moving_iff)
set_option autoImplicit false
set_option maxHeartbeats 16000000

def Needs (p : Continue.Padding) (n : Nat) :=
  GainTwentyFour.Needs p n ∧
  (28581052 < n → 5 ≤ p.above) ∧ (32035818 < n → 6 ≤ p.below)

theorem growth {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 33554432) : Fits (ant band) p.target n ↔ Needs p n := by
  by_cases early : n ≤ 25165824
  · rw [GainTwentyFour.growth original early,Needs]
    exact ⟨fun h => ⟨h,by omega,by omega⟩,And.left⟩
  have prev := GainTwentyFour.growth original (Nat.le_refl 25165824)
  change p.source = (⟨-88,-96,192,192,4⟩ : Replay.Frame) at original
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at original
  constructor
  · intro fits
    refine ⟨?_,fun a => ?_,fun b => ?_⟩
    · have forced := prev.mp (fun i hi => fits i (by omega))
      unfold GainTwentyFour.Needs GainSixteen.Needs GainEight.Needs GainFour.Needs at forced ⊢
      omega
    · have h := landing first_exit0.2.1 fits a
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.height] at h
      omega
    · have h := landing first_exit1.2.1 fits b
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.height] at h
      omega
  · rintro ⟨old,a,b⟩
    unfold GainTwentyFour.Needs GainSixteen.Needs GainEight.Needs GainFour.Needs at old
    by_cases h0 : n ≤ 28581052
    · apply covers prior0 h0
      simp only [Octa.Repack.contains,grid0,pad0,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    by_cases h1 : n ≤ 32035818
    · apply covers prior1 h1
      simp only [Octa.Repack.contains,grid1,pad1,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    apply covers replay le
    simp only [Octa.Repack.contains,grid,pad1,Continue.Padding.target,
      Continue.Padding.height,Continue.Padding.width]
    omega

/-- Exact success of the executable moving-window checker for every prefix,
every choice of margins and every per-cell bit budget. -/
theorem accepted {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 33554432) (k : Nat) :
    (∃ b, MovingReplay.run { p.target with bits := k } (ant band) n initial = some b) ↔
    Needs p n ∧ Thresholds k n := by
  rw [moving_iff,SparseReplay.start]
  exact and_congr (growth original le) (budget k n)

theorem full {p : Continue.Padding} (original : p.source = GainFour.LLRRLLR.grid0) (k : Nat) :
    (∃ b, MovingReplay.run { p.target with bits := k } (ant band) 33554432 initial = some b) ↔
    5 ≤ p.left ∧ 5 ≤ p.right ∧ 6 ≤ p.below ∧ 5 ≤ p.above ∧ 3 ≤ k := by
  rw [accepted original (Nat.le_refl _),Needs,GainTwentyFour.Needs,
      GainSixteen.Needs,GainEight.Needs,GainFour.Needs,Thresholds]
  omega

end AtlasFrontier.GainThirtyTwo
