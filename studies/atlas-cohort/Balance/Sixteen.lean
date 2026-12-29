import Balance.Encode
import Mega16

/-! Apply the same representation criterion to the new endpoint.
Allow partial tiles, even when the logical height is not divisible by 16. -/
namespace AtlasFrontier.Balance
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536

namespace Sixteen
open Mega16 Mega16.LLRRRRLRRLRLRLRR

theorem witness : finish.symbols (0,0) = 15 := by
  rw [tight_endpoint]
  decide +kernel

theorem possible (f : Replay.Frame) :
    (∃ a, finish = SparseReplay.decode f a) ↔
    (f.west ≤ -172 ∧ 147 < f.west + f.width ∧
     f.south ≤ -151 ∧ 160 < f.south + f.height) ∧ 4 ≤ f.bits := by
  rw [encodable_iff,Fits,exact_support]
  have lower : 2^3 ≤ finish.symbols (0,0) := by rw [witness]; decide
  have upper : ∀ z, finish.symbols z < 2^(3+1) := by
    rw [tight_endpoint]
    exact (fits_decode tight reduced).2
  exact and_congr_right fun _ => bit_width f finish lower upper

def box : Replay.Frame := ⟨-172,-151,320,312,4⟩

theorem minimum :
    (∃ a, finish = SparseReplay.decode box a) ∧
    ∀ (f : Replay.Frame) (a : Snapshot), finish = SparseReplay.decode f a →
      99840 ≤ f.width*f.height ∧
      (f.width*f.height = 99840 ↔
       f.west = -172 ∧ f.south = -151 ∧ f.width = 320 ∧ f.height = 312) := by
  refine ⟨(possible box).mpr (by decide),?_⟩
  intro f a h
  obtain ⟨w,y⟩ := minimum_size h
  refine ⟨Nat.mul_le_mul w y,?_,?_⟩
  · have b := required_bounds h
    have := Nat.mul_le_mul_left f.width y
    have := Nat.mul_le_mul_right f.height w
    omega
  · rintro ⟨_,_,x,z⟩
    rw [x,z]

end Sixteen
end AtlasFrontier.Balance
