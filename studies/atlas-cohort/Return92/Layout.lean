import Return92.Tape
import Return92

/-! A staircase cut through the terminal field. Above each column's
cut the tape must agree exactly with the expanded local entrance.
At the nine steps themselves check the remote nonzero digits separately. -/
namespace AtlasFrontier.LastFailure.Return92
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false
attribute [local irreducible] orbit

def limit (x : Int) : Int :=
  if -287 ≤ x then 155 else if -292 ≤ x then -5 else if -304 ≤ x then -7
  else if -306 ≤ x then -9 else if -307 ≤ x then -28 else if -311 ≤ x then -30
  else if -312 ≤ x then -33 else if -313 ≤ x then -38 else if -315 ≤ x then -220
  else -229

def strip (x : Int) : Panel := ⟨x,limit x+1,1,(173-limit x).toNat⟩

def covered (ms : List GainOnly.Test) (z : Cell) (v : Nat) :=
  decide (frame.Inside z) && ms.any fun t => t.covers frame z v

def upper (ms : List GainOnly.Test) :=
  (List.range 31).all fun i => (strip (i-316 : Int)).cells.all fun z =>
    covered ms z ((band.expand start).symbols z)

def remote (ms : List GainOnly.Test) :=
  marks.all fun z => decide (axis.idle z ∧ frame.Inside z) && ms.any fun t =>
    let v := frame.digit t.expected (slot frame z)
    decide (v ≠ 0) && t.covers frame z v

theorem remote_layout : remote tests = true := by decide +kernel

theorem counts : tests.length = 38 ∧
    ((List.range 31).map fun (i : Nat) => (strip (i-316 : Int)).height).sum = 6068 ∧
    marks.length = 9 := by decide +kernel

theorem frontier (x : Int) (l : -316 ≤ x) (r : x ≤ -288) :
    limit x ≤ -5 ∧ ∃ a ∈ marks, a.1 ≤ x ∧ limit x = a.2 := by
  have check : ((List.range 29).all fun i =>
      let u := (i-316 : Int)
      decide (limit u ≤ -5) && marks.any fun a => decide (a.1 ≤ u ∧ limit u = a.2)) = true :=
    by decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    List.any_eq_true] at check
  have eq : x = ((x+316).toNat : Int)-316 := by omega
  rw [eq]
  exact check _ (by omega)

theorem upper_layout : upper tests = true := by decide +kernel

end AtlasFrontier.LastFailure.Return92
