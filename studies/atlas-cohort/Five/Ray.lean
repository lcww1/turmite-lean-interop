import Five.Corners
import Five.Schedule

/-! Corner phases on the entrance tape at the peak. Nonzero entries
past the first copy are included. -/
namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit
open TurmiteInterop.Replay

def tip (x : Int) (m : Nat) : Cell := (x,74-5*(m : Int))

def digit (x : Int) (m j : Nat) : Nat :=
  if j = 0 then
    match m with
    | 3 => if x = -70 then 0 else 1
    | 4 => if x = -71 then 4 else 5
    | 5 => if x = -70 then 5 else if x = -71 then 1 else 0
    | 6 => if x = -70 then 4 else if x = -71 then 1 else 0
    | _ => 0
  else if j = 1 ∧ m = 6 ∧ x = -70 then 1 else 0

theorem samples :
    ([-70,-71,-72].all fun x =>
      [3,4,5,6,7].all fun m => [0,1,2].all fun j =>
        decide (grid.read at905365.board (shift (scale axis.d m) j (tip x m)) =
          digit x m j)) = true := by decide +kernel

theorem ray {x : Int} {m : Nat} (hx : x ∈ [-70,-71,-72]) (hm : m ∈ [3,4,5,6,7])
    (j : Nat) :
    (orbit band.word 905365).symbols (shift (scale axis.d m) j (tip x m)) =
      digit x m j := by
  rw [(Comparison.state_at seg905365).2.2]
  by_cases small : j < 3
  · have set : j ∈ [0,1,2] := by simp; omega
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp samples x hx) m hm) j set)
  have out : ¬ grid.Inside (shift (scale axis.d m) j (tip x m)) := by
    simp at hm hx
    have big : (j : Int) * ((m : Int) * -7) ≤ (j:Int) * -21 :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    intro h
    have H := h.1
    simp [grid,shift,tip,axis,Diagonal.d,Diagonal.sx,Diagonal.sy,scale] at H
    omega
  rw [show grid.read at905365.board _ = 0 from ite_eq_right out]
  simp [digit,show j ≠ 0 by omega,show j ≠ 1 by omega]

end AtlasFrontier.Five
