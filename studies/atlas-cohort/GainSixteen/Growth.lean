import GainEight.Growth
import GainSixteen.LLRRLLR

/-! All fifteen frame changes on the original tile grid. A landing may
lie outside the current frame until the ant makes the following move. -/
namespace AtlasFrontier.GainSixteen
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR
open GainFour (Fits landing covers)
open GainEight (Thresholds budget moving_iff)
set_option autoImplicit false
set_option maxHeartbeats 16000000

def Needs (p : Continue.Padding) (n : Nat) :=
  GainEight.Needs p n ∧
  (8425289 < n → 3 ≤ p.left) ∧ (8433486 < n → 3 ≤ p.below) ∧
  (11956332 < n → 3 ≤ p.above) ∧ (13977351 < n → 4 ≤ p.right) ∧
  (15037997 < n → 4 ≤ p.left) ∧ (15508486 < n → 4 ≤ p.below)

theorem growth {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 16777216) : Fits (ant band) p.target n ↔ Needs p n := by
  by_cases early : n ≤ 8388608
  · rw [GainEight.growth original early,Needs]
    exact ⟨fun h => ⟨h,by omega,by omega,by omega,by omega,by omega,by omega⟩,And.left⟩
  have prev := GainEight.growth original (Nat.le_refl 8388608)
  change p.source = (⟨-88,-96,192,192,4⟩ : Replay.Frame) at original
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at original
  constructor
  · intro fits
    refine ⟨?_,fun a => ?_,fun b => ?_,fun c => ?_,fun d => ?_,fun e => ?_,fun f => ?_⟩
    · have forced := prev.mp (fun i hi => fits i (by omega))
      unfold GainEight.Needs GainFour.Needs at forced ⊢
      omega
    · have h := landing first_exit0.2.1 fits a
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.width] at h
      omega
    · have h := landing first_exit1.2.1 fits b
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.height] at h
      omega
    · have h := landing first_exit2.2.1 fits c
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.height] at h
      omega
    · have h := landing first_exit3.2.1 fits d
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.width] at h
      omega
    · have h := landing first_exit4.2.1 fits e
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.width] at h
      omega
    · have h := landing first_exit5.2.1 fits f
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.height] at h
      omega
  · rintro ⟨old,a,b,c,d,e,f⟩
    unfold GainEight.Needs GainFour.Needs at old
    by_cases h0 : n ≤ 8425289
    · apply covers prior0 h0
      simp only [Octa.Repack.contains,grid0,pad0,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    by_cases h1 : n ≤ 8433486
    · apply covers prior1 h1
      simp only [Octa.Repack.contains,grid1,pad1,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    by_cases h2 : n ≤ 11956332
    · apply covers prior2 h2
      simp only [Octa.Repack.contains,grid2,pad2,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    by_cases h3 : n ≤ 13977351
    · apply covers prior3 h3
      simp only [Octa.Repack.contains,grid3,pad3,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    by_cases h4 : n ≤ 15037997
    · apply covers prior4 h4
      simp only [Octa.Repack.contains,grid4,pad4,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    by_cases h5 : n ≤ 15508486
    · apply covers prior5 h5
      simp only [Octa.Repack.contains,grid5,pad5,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    apply covers replay le
    simp only [Octa.Repack.contains,grid,pad5,Continue.Padding.target,
      Continue.Padding.height,Continue.Padding.width]
    omega

/-- Exact success of the executable moving-window checker for every prefix,
every choice of margins and every per-cell bit budget. -/
theorem accepted {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 16777216) (k : Nat) :
    (∃ b, MovingReplay.run { p.target with bits := k } (ant band) n initial = some b) ↔
    Needs p n ∧ Thresholds k n := by
  rw [moving_iff,SparseReplay.start]
  exact and_congr (growth original le) (budget k n)

theorem full {p : Continue.Padding} (original : p.source = GainFour.LLRRLLR.grid0) (k : Nat) :
    (∃ b, MovingReplay.run { p.target with bits := k } (ant band) 16777216 initial = some b) ↔
    4 ≤ p.left ∧ 4 ≤ p.right ∧ 4 ≤ p.below ∧ 3 ≤ p.above ∧ 3 ≤ k := by
  rw [accepted original (Nat.le_refl _),Needs,GainEight.Needs,GainFour.Needs,Thresholds]
  omega

end AtlasFrontier.GainSixteen
