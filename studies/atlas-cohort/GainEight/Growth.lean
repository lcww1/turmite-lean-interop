import GainFour.Growth
import GainEight.Bounds
import GainEight.Aligned
import GainEight.LLRRLLR

/-! Combine the seven earlier exits with two further departures.
All margins count whole 16 by 16 tiles from the original 192 by 192 frame. -/
namespace AtlasFrontier.GainEight
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR LastFailure.LLRRLLR
open GainFour (Fits landing covers)
set_option autoImplicit false
set_option maxHeartbeats 8000000

def Needs (p : Continue.Padding) (n : Nat) :=
  GainFour.Needs p n ∧ (4902580 < n → 2 ≤ p.above) ∧ (7530411 < n → 3 ≤ p.right)

theorem growth {p : Continue.Padding} {n : Nat} (original : p.source = GainFour.LLRRLLR.grid0)
    (le : n ≤ 8388608) : Fits (ant band) p.target n ↔ Needs p n := by
  by_cases early : n ≤ 4194304
  · rw [GainFour.growth original early,Needs]
    exact ⟨fun h => ⟨h,by omega,by omega⟩,And.left⟩
  have prev := GainFour.growth original (Nat.le_refl 4194304)
  change p.source = (⟨-88,-96,192,192,4⟩ : Replay.Frame) at original
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at original
  constructor
  · intro fits
    refine ⟨?_,fun north => ?_,fun east => ?_⟩
    · have forced := prev.mp (fun i hi => fits i (by omega))
      unfold GainFour.Needs at forced ⊢
      omega
    · have h := landing first_exit0.2.1 fits north
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.height] at h
      omega
    · have h := landing first_exit1.2.1 fits east
      simp only [Replay.Frame.Inside,Continue.Padding.target,Continue.Padding.width] at h
      omega
  · rintro ⟨old,north,east⟩
    unfold GainFour.Needs at old
    by_cases h0 : n ≤ 4902580
    · apply covers prior0 h0
      simp only [Octa.Repack.contains,grid0,pad0,Continue.Padding.source,
        Continue.Padding.target,Continue.Padding.height,Continue.Padding.width]
      omega
    by_cases h1 : n ≤ 7530411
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
    (le : n ≤ 8388608) (k : Nat) :
    (∃ b, MovingReplay.run { p.target with bits := k } (ant band) n initial = some b) ↔
    Needs p n ∧ Thresholds k n := by
  rw [moving_iff,SparseReplay.start]
  exact and_congr (growth original le) (budget k n)

theorem full {p : Continue.Padding} (original : p.source = GainFour.LLRRLLR.grid0) (k : Nat) :
    (∃ b, MovingReplay.run { p.target with bits := k } (ant band) 8388608 initial = some b) ↔
    2 ≤ p.left ∧ 3 ≤ p.right ∧ 2 ≤ p.below ∧ 2 ≤ p.above ∧ 3 ≤ k := by
  rw [accepted original (Nat.le_refl _),Needs,GainFour.Needs,Thresholds]
  omega

/-- Obtain the complete three-bit replay from the original four-bit proof.
No second chain of intermediate tapes is required. -/
theorem three_bits :
    ∃ b, MovingReplay.run three (ant band) 8388608 initial = some b ∧
      decode three b = decode grid at8388608 := by
  let p : Continue.Padding := ⟨-88,-96,12,12,2,3,2,2,4⟩
  have success : ∃ b, MovingReplay.run three (ant band) 8388608 initial = some b :=
    (full (p := p) rfl 3).mpr (by decide)
  obtain ⟨b,h⟩ := success
  refine ⟨b,h,?_⟩
  rw [MovingReplay.run_eq] at h
  exact (run_sound h).from_blank.1.symm.trans endpoint

end AtlasFrontier.GainEight
