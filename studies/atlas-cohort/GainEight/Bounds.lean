import GainEight.Criterion
import GainFour.Logic
import WrapCases.GainData
import Frontier.Classification

/-! Sharp bit thresholds for the LLRRLLR walk, and a reusable test for
all frames that can store a given state. -/
namespace AtlasFrontier.GainEight
open TurmiteInterop TurmiteInterop.SparseReplay LastFailure.LLRRLLR
set_option autoImplicit false

/-- The first writes of phases 1, 2 and 4 occur on moves 1, 5 and 13. -/
def Thresholds (k n : Nat) :=
  (1 ≤ n → 1 ≤ k) ∧ (5 ≤ n → 2 ≤ k) ∧ (13 ≤ n → 3 ≤ k)

theorem budget (k n : Nat) :
    Capacity (ant band) blank k n ↔ Thresholds k n := by
  constructor
  · intro room
    have require (i j : Nat) (witness : 2^j ≤ deposit (ant band) blank i) (le : i+1 ≤ n) :
        j+1 ≤ k := by
      have less := Nat.lt_of_le_of_lt witness (room i le)
      apply Nat.le_of_not_lt
      intro notEnough
      exact Nat.not_le_of_gt less (Nat.pow_le_pow_right (by decide) (show k ≤ j by omega))
    exact ⟨require 0 0 (by decide +kernel), require 4 1 (by decide +kernel),
      require 12 2 (by decide +kernel)⟩
  · rintro ⟨a,b,c⟩
    by_cases enough : 3 ≤ k
    · exact alphabet_bound (Nat.le_trans (by decide : (ant band).turns.length ≤ 2^3)
        (Nat.pow_le_pow_right (by decide) enough))
    intro i hi
    have low (m bits : Nat) (mem : i < m) (le : bits ≤ k)
        (ok : ((List.range m).all fun j => decide (deposit (ant band) blank j < 2^bits)) = true) :
        deposit (ant band) blank i < 2^k :=
      Nat.lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr mem)))
        (Nat.pow_le_pow_right (by decide) le)
    by_cases early : n ≤ 4
    · exact low 4 1 (by omega) (by omega) (by decide +kernel)
    · exact low 12 2 (by omega) (by omega) (by decide +kernel)

/-- Once a tight snapshot and a phase requiring its top bit are known,
all other lossless frame choices follow by geometric inclusion and bit count. -/
theorem encodings {g : Replay.Frame} {a : Snapshot} {s : State} {k : Nat} {z : Cell}
    (eq : s = decode g a) (edges : GainFour.Limits s g)
    (width : g.bits = k+1) (high : 2^k ≤ s.symbols z) (f : Replay.Frame) :
    (∃ b, s = decode f b) ↔ Octa.Repack.contains f g ∧ g.bits ≤ f.bits := by
  have fits : Balance.Fits g s := eq.symm ▸ Balance.fits_decode g a
  have size : ∀ x, s.symbols x < 2^(k+1) := by rw [← width]; exact fits.2
  have bits : (∀ x, s.symbols x < 2^f.bits) ↔ g.bits ≤ f.bits := by
    rw [width]; exact Balance.bit_width f s high size
  constructor
  · intro h
    obtain ⟨b,hb⟩ := h
    exact ⟨edges.contained hb,bits.mp ((Balance.encodable_iff f s).mp ⟨b,hb⟩).2⟩
  · rintro ⟨box,enough⟩
    refine (Balance.encodable_iff f s).mpr ⟨fun x nz => ?_,bits.mpr enough⟩
    have inside := fits.1 x nz
    unfold Octa.Repack.contains at box
    unfold Replay.Frame.Inside at inside ⊢
    omega
end AtlasFrontier.GainEight
