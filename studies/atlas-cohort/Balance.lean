import Balance.Encode
import Mega8

/-! Characterize every rectangular sparse representation of the two
endpoints in BALANCE.md. Frame area is the logical number of cells.
The number of physical tiles rounds each dimension up separately. -/

namespace AtlasFrontier.Balance
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536

namespace Four
open Mega4 Mega4.LLRRRRLRRLRLRLRR

theorem witness : finish.symbols (-1,0) = 15 := by
  rw [tight_endpoint]
  decide +kernel

theorem possible (f : Replay.Frame) :
    (∃ a, finish = SparseReplay.decode f a) ↔
    (f.west ≤ -104 ∧ 96 < f.west + f.width ∧
     f.south ≤ -92 ∧ 112 < f.south + f.height) ∧ 4 ≤ f.bits := by
  rw [encodable_iff,Fits,exact_support]
  have lower : 2^3 ≤ finish.symbols (-1,0) := by rw [witness]; decide
  have upper : ∀ z, finish.symbols z < 2^(3+1) := by
    rw [tight_endpoint]
    exact (fits_decode tight reduced).2
  exact and_congr_right fun _ => bit_width f finish lower upper

def box : Replay.Frame := ⟨-104,-92,201,205,4⟩

theorem minimum :
    (∃ a, finish = SparseReplay.decode box a) ∧
    ∀ (f : Replay.Frame) (a : Snapshot), finish = SparseReplay.decode f a →
      41205 ≤ f.width*f.height ∧
      (f.width*f.height = 41205 ↔
       f.west = -104 ∧ f.south = -92 ∧ f.width = 201 ∧ f.height = 205) := by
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

end Four

namespace Eight
open Mega8 Mega8.LLRRRRLRRLRLRLRR

theorem witness : finish.symbols (0,0) = 13 := by
  rw [tight_endpoint]
  decide +kernel

theorem possible (f : Replay.Frame) :
    (∃ a, finish = SparseReplay.decode f a) ↔
    (f.west ≤ -134 ∧ 118 < f.west + f.width ∧
     f.south ≤ -110 ∧ 135 < f.south + f.height) ∧ 4 ≤ f.bits := by
  rw [encodable_iff,Fits,exact_support]
  have lower : 2^3 ≤ finish.symbols (0,0) := by rw [witness]; decide
  have upper : ∀ z, finish.symbols z < 2^(3+1) := by
    rw [tight_endpoint]
    exact (fits_decode tight reduced).2
  exact and_congr_right fun _ => bit_width f finish lower upper

def box : Replay.Frame := ⟨-134,-110,253,246,4⟩

theorem minimum :
    (∃ a, finish = SparseReplay.decode box a) ∧
    ∀ (f : Replay.Frame) (a : Snapshot), finish = SparseReplay.decode f a →
      62238 ≤ f.width*f.height ∧
      (f.width*f.height = 62238 ↔
       f.west = -134 ∧ f.south = -110 ∧ f.width = 253 ∧ f.height = 246) := by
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

end Eight
end AtlasFrontier.Balance
