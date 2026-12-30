import LastFailure.Intervals
import GapTypes.Partners
import GapBlank.Copies

/-! The earlier of the two LLRL gaps compares both ends of a mark.
The second gap compares just one. -/
namespace AtlasFrontier.LastFailure.LLRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Replay TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

private theorem values :
    (orbit band.word 256241).symbols (-37,50) = 0 ∧
    (orbit band.word 256241).symbols (-33,54) = 2 ∧
    (orbit band.word 256241).symbols (-29,58) = 0 := by
  rw [(Comparison.state_at seg256241).2.2]
  decide +kernel

/-- These are all physical discrepancies, including the blank corner
whose comparison against a nonzero mark is missed by listing marks alone. -/
theorem pairs (S j : Nat) (late : 256284 ≤ S) (z : Cell) (l r : Nat) :
    Clash band.word S 384 (4,4) j z l r ↔
      (z = (-33,54) ∧ l = 2 ∧ r = 0 ∧
        ((256318 ≤ S ∧ S < 256470 ∧ j = 1) ∨ (256702 ≤ S ∧ S < 256854 ∧ j = 0))) ∨
      (z = (-37,50) ∧ l = 0 ∧ r = 2 ∧ 256318 ≤ S ∧ S < 256470 ∧ j = 0) := by
  have h := solver.tail.partners (j:=j) (z:=z) (l:=l) (r:=r)
    (S:=S) (by omega) (by omega) (by decide : 0 < 1)
  rw [copies _ _ late,copies _ _ late] at h
  have pull : shift (scale axis.d 1) 1 z = (-33,54) ↔ z = (-37,50) := by
    change shift (4,4) 1 z = (-33,54) ↔ _
    simp [shift,Prod.ext_iff]
    omega
  rw [pull] at h
  refine h.trans ?_
  have x : shift (scale axis.d 1) 1 (-33,54) = (-29,58) := by decide
  have y : shift (scale axis.d 1) 1 (-37,50) = (-33,54) := by decide
  by_cases left : z = (-33,54)
  · subst z
    simp only [x,values.2.1,values.2.2]
    constructor <;> intro h <;> simp [Prod.ext_iff] at h ⊢ <;> omega
  by_cases right : z = (-37,50)
  · subst z
    simp only [y,values.1,values.2.1]
    constructor <;> intro h <;> simp [Prod.ext_iff] at h ⊢ <;> omega
  simp [left,right]

end AtlasFrontier.LastFailure.LLRL
