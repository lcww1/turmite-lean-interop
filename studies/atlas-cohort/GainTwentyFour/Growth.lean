import GainSixteen.Growth
import GainTwentyFour.LLRRLLR

/-! All nineteen frame changes on the original tile grid. A landing may
lie outside the current frame until the ant makes the following move. -/
namespace AtlasFrontier.GainTwentyFour
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR
open GainFour (Fits landing covers)
open GainEight (Thresholds budget moving_iff)
set_option autoImplicit false
set_option maxHeartbeats 16000000

def Needs (p : Continue.Padding) (n : Nat) :=
  GainSixteen.Needs p n ∧
  (18016928 < n → 4 ≤ p.above) ∧ (20989677 < n → 5 ≤ p.left) ∧
  (21595974 < n → 5 ≤ p.below) ∧ (24713723 < n → 5 ≤ p.right)

theorem growth {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 25165824) : Fits (ant band) p.target n ↔ Needs p n := by
  by_cases early : n ≤ 16777216
  · rw [GainSixteen.growth original early,Needs]
    exact ⟨fun h => ⟨h,by omega,by omega,by omega,by omega⟩,And.left⟩
  have prev := GainSixteen.growth original (Nat.le_refl 16777216)
  change p.source = (⟨-88,-96,192,192,4⟩ : Replay.Frame) at original
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at original
  constructor
  · intro fits
    refine ⟨?_,fun a => ?_,fun b => ?_,fun c => ?_,fun d => ?_⟩
    · have forced := prev.mp (fun i hi => fits i (by omega))
      unfold GainSixteen.Needs GainEight.Needs GainFour.Needs at forced ⊢
      omega
    · have h := landing first_exit0.2.1 fits a
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.height] at h
      omega
    · have h := landing first_exit1.2.1 fits b
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.width] at h
      omega
    · have h := landing first_exit2.2.1 fits c
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.height] at h
      omega
    · have h := landing first_exit3.2.1 fits d
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.width] at h
      omega
  · rintro ⟨old,a,b,c,d⟩
    unfold GainSixteen.Needs GainEight.Needs GainFour.Needs at old
    by_cases h0 : n ≤ 18016928
    · apply covers prior0 h0
      simp only [Octa.Repack.contains,grid0,pad0,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    by_cases h1 : n ≤ 20989677
    · apply covers prior1 h1
      simp only [Octa.Repack.contains,grid1,pad1,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    by_cases h2 : n ≤ 21595974
    · apply covers prior2 h2
      simp only [Octa.Repack.contains,grid2,pad2,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    by_cases h3 : n ≤ 24713723
    · apply covers prior3 h3
      simp only [Octa.Repack.contains,grid3,pad3,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    apply covers replay le
    simp only [Octa.Repack.contains,grid,pad3,Continue.Padding.target,
      Continue.Padding.height,Continue.Padding.width]
    omega

/-- Exact success of the executable moving-window checker for every prefix,
every choice of margins and every per-cell bit budget. -/
theorem accepted {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 25165824) (k : Nat) :
    (∃ b, MovingReplay.run { p.target with bits := k } (ant band) n initial = some b) ↔
    Needs p n ∧ Thresholds k n := by
  rw [moving_iff,SparseReplay.start]
  exact and_congr (growth original le) (budget k n)

theorem full {p : Continue.Padding} (original : p.source = GainFour.LLRRLLR.grid0) (k : Nat) :
    (∃ b, MovingReplay.run { p.target with bits := k } (ant band) 25165824 initial = some b) ↔
    5 ≤ p.left ∧ 5 ≤ p.right ∧ 5 ≤ p.below ∧ 4 ≤ p.above ∧ 3 ≤ k := by
  rw [accepted original (Nat.le_refl _),Needs,GainSixteen.Needs,GainEight.Needs,GainFour.Needs,Thresholds]
  omega

end AtlasFrontier.GainTwentyFour
