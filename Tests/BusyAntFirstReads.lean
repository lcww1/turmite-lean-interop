module

public import Tests.BusyAnt

/-! A lower bound from the first 104 departures of the fixed standard cycle.
   Coordinates may be mapped into the actual walk by ANY injection.
   This is a theorem about a supplied block of observed sites and colours. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Tests.BusyAnt.FirstReads
open Onset Itinerary
set_option maxRecDepth 10000
set_option maxHeartbeats 40000000

abbrev Event := Cell × Bool

def events (a : Cell × Side) : List Char → List Event
  | [] => []
  | t::ts => (a.1, t == 'L') :: events (advance a t) ts

def need (seen : List Cell) : List Event → Nat
  | [] => 0
  | (z,b)::es =>
    (if b = true ∧ z ∉ seen then 1 else 0) + need (z :: seen) es

def Follows (f : Cell → Cell) (s : State) : List Event → Prop
  | [] => True
  | (z,b)::es => s.cell = f z ∧ (b = true ↔ s.read ≠ 0) ∧ Follows f (step binary s) es

theorem forced {f : Cell → Cell} (hf : Function.Injective f)
    (es : List Event) (s : State) (seen fuel : List Cell)
    (h : Follows f s es)
    (support : ∀ x, x ∉ seen → s.symbols (f x) ≠ 0 → f x ∈ fuel) :
    need seen es ≤ fuel.length := by
  induction es generalizing s seen fuel with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    obtain ⟨z,b⟩ := e
    obtain ⟨hz,hb,rest⟩ := h
    have keep (x : Cell) (hx : x ∉ z :: seen) (nonzero : (step binary s).symbols (f x) ≠ 0) :
        f x ≠ f z ∧ f x ∈ fuel := by
      simp only [List.mem_cons,not_or] at hx
      have ne : f x ≠ f z := fun he => hx.1 (hf he)
      exact ⟨ne,support x hx.2 (by simpa only [step,hz,ite_eq_right ne] using nonzero)⟩
    rw [need]
    split
    next ok =>
      have mem := support z ok.2 (by rw [← hz]; exact hb.mp ok.1)
      have le := ih _ (z::seen) (fuel.erase (f z)) rest
        (fun x hx nz => (List.mem_erase_of_ne (keep x hx nz).1).mpr (keep x hx nz).2)
      have size := List.length_erase_of_mem mem
      have pos := List.length_pos_of_mem mem
      omega
    next no =>
      rw [Nat.zero_add]
      exact ih _ _ fuel rest (fun x hx nz => (keep x hx nz).2)

def tailBlock (j : Nat) := events ((0,0),.north) (cycle.rotateLeft j)
def oneBlock (j : Nat) : List Event :=
  ((0,-1),cycle[(j+103)%104]? == some 'R') :: tailBlock j
def eligible := departures.map fun j => (j+1)%104

theorem table0 : ((List.range 104).all fun j =>
    decide (11 ≤ need [] (tailBlock j)) &&
    decide (need [] (tailBlock j) = 11 → j = 44 ∨ j = 77)) = true := by decide +kernel

theorem table1 : (eligible.all fun j =>
    decide (13 ≤ need [] (oneBlock j)) &&
    decide (need [] (oneBlock j) = 13 → j = 39)) = true := by decide +kernel

variable {f : Cell → Cell} {s : State} {j : Nat} {paint : List Cell}

theorem immediate (hf : Function.Injective f) (hj : j < 104)
    (h : Follows f s (tailBlock j)) (cover : ∀ x, s.symbols x ≠ 0 → x ∈ paint) :
    11 ≤ paint.length ∧ (paint.length = 11 → j = 44 ∨ j = 77) := by
  have bound := forced hf _ _ [] paint h (fun x _ => cover (f x))
  have test := List.all_eq_true.mp table0 j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  exact ⟨Nat.le_trans test.1 bound,fun eq => test.2 (by omega)⟩

theorem one (hf : Function.Injective f) (hj : j ∈ eligible)
    (h : Follows f s (oneBlock j)) (cover : ∀ x, s.symbols x ≠ 0 → x ∈ paint) :
    13 ≤ paint.length ∧ (paint.length = 13 → j = 39) := by
  have bound := forced hf _ _ [] paint h (fun x _ => cover (f x))
  have test := List.all_eq_true.mp table1 j hj
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  exact ⟨Nat.le_trans test.1 bound,fun eq => test.2 (by omega)⟩

end TurmiteInterop.Tests.BusyAnt.FirstReads
