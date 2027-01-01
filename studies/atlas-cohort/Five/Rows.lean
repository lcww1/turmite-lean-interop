import Five.Census

/-! Exactly two adjacent rows of the six-period box have a second change.
One is the corner ray. Its neighbour is not a corner. -/
namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

theorem copy_one {i m : Nat} (lo : 3016 ≤ i) (hi : i < 3048)
    (hm : m ∈ [3,4,5,6,7]) (z : Cell) :
    (∃ l r, Clash band.word (905365+i) (610*m) (scale axis.d m) 1 z l r) ↔
      i < 3036 ∧ m = 6 ∧ (z = (-112,14) ∨ z = (-112,15)) := by
  rw [← enumerates lo hi hm,(numbers i hm).2]
  have c : east i = -70 ↔ i < 3036 := by
    unfold east;split <;> (try split) <;> omega
  simp only [second,c]
  split <;> simp_all

theorem adjacent {i : Nat} (lo : 3016 ≤ i) (hi : i < 3036) :
    let v := scale axis.d 6
    let S := 905365+i
    ¬ axis.Corner band.word S (610*6) (-70,45) ∧
    Clash band.word S (610*6) v 0 (-70,45) 4 1 ∧
    Clash band.word S (610*6) v 1 (-112,15) 1 0 := by
  have h : i < 3048 := by omega
  have e : east i = -70 := by simp [east,hi]
  have pos : 0 < 6 := by decide
  have step (j l r : Nat) := solver.tail.literal (l:=l) (r:=r) (u:=(-70,45)) (j:=j)
    (by omega) (by omega) pos (box_edges lo h pos)
  have first := (step 0 4 1).mpr (by rw [e,(Comparison.state_at seg905365).2.2];decide +kernel)
  have next := (step 1 1 0).mpr (by rw [e,(Comparison.state_at seg905365).2.2];decide +kernel)
  refine ⟨?_,first,next⟩
  intro corner
  have eq := ((changing lo h (m:=6) (by decide) 0 (-70,45) 4 1).mp ⟨corner,first⟩).1
  rw [e] at eq
  contradiction

end AtlasFrontier.Five
