import GapTypes.Table

/-! Restrict a marked rectangle test to an interval of starts.
A single band can cover a half-infinite range of lag multipliers. -/
namespace AtlasFrontier.LastFailure.Diagonal.Band
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false

def window (b : Band) (a : Diagonal) (M : List Cell) (plan : List Profile)
    (p lo hi : Nat) (ok : Bool) :=
  (List.range (hi/p+1)).all fun k => plan.all fun g =>
    decide (k*p+g.stop ≤ lo ∨ hi ≤ k*p+g.lo) || b.test a M g.box k ok

theorem window_iff {a : Diagonal} {w : Word} {T p wait m i lo hi : Nat}
    {M : List Cell} {plan : List Profile} {b : Band} {ok : Bool}
    (s : a.Solver w T wait p M plan) (lb : 0 < b.lo) (mem : b.Includes m)
    (h : b.window a M plan p lo hi ok = true)
    (early : wait ≤ i) (l : lo ≤ i) (r : i < hi) :
    Good w (T+i) (p*m) (scale a.d m) ↔ ok = true := by
  have hp := s.phase.positive
  have hm := Nat.lt_of_lt_of_le lb mem.1
  obtain ⟨g,inside,left,right⟩ := s.cover _ (Nat.mod_lt i hp)
  have div := Nat.mod_add_div i p
  have order : i/p ≤ hi/p := Nat.div_le_div_right (Nat.le_of_lt r)
  have bound := List.all_eq_true.mp (List.all_eq_true.mp h (i/p)
    (List.mem_range.mpr (by omega))) _ inside
  rw [Nat.mul_comm (i/p)] at bound
  simp only [Bool.or_eq_true,decide_eq_true_eq] at bound
  rcases bound with skip|valid
  · omega
  have eq : T+i%p+p*(i/p) = T+i := by omega
  rw [← eq,s.tail.passes_iff s.boundary (by omega) hm (s.hulls g inside _ left right)]
  rw [test_sound s.tail.pos hm lb mem valid]

end AtlasFrontier.LastFailure.Diagonal.Band
