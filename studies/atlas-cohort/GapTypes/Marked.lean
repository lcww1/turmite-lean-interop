import GapTypes.Table

/-! Certify a marked extreme corner on a whole interval of starts. A
single interval may cross a profile boundary or a period boundary. -/
namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit

namespace LastFailure.Diagonal

/-- A nonzero unread symbol at the intersection of two extreme edges
rules out every rectangle, including enlargements of the tight box. -/
theorem Edges.blocked {a : Diagonal} {w : Word} {T E S p m : Nat} {z : Cell}
    (c : a.Tail w T E p) (lo : T ≤ S) (idle : a.idle z)
    (ink : (orbit w T).symbols z ≠ 0)
    (edges : a.Edges w S (p*m) (a.X z) (a.Y z)) :
    ¬ Good w S (p*m) (scale a.d m) := by
  rintro ⟨V,r⟩
  apply ink
  apply c.absent lo r idle
  apply edges.forced r (fun t ht => c.never t (by omega)) idle
  exact ⟨0,by simp⟩

/-- A physical corner that is never read on the translating tail,
with its actual phase at the selected start. -/
def AtCorner (a : Diagonal) (w : Word) (S q : Nat) (z : Cell) (c : Nat) :=
  a.Edges w S q (a.X z) (a.Y z) ∧ a.idle z ∧ (orbit w S).symbols z = c

/-- One interval [lo, stop) of offsets with a single obstructing cell. -/
structure Contact where
  m : Nat
  lo : Nat
  stop : Nat
  cell : Cell
  phase : Nat

namespace Contact
variable {a : Diagonal} {w : Word} {T wait p K i : Nat} {M : List Cell}
  {plan : List Profile} {r : Contact}

def Covers (r : Contact) (m i : Nat) := m = r.m ∧ r.lo ≤ i ∧ i < r.stop

def check (r : Contact) (a : Diagonal) (plan : List Profile) (p K : Nat)
    (read : Cell → Nat) :=
  decide (0 < r.m ∧ r.lo < r.stop ∧ r.stop ≤ p*K ∧ a.idle r.cell ∧
    read r.cell = r.phase ∧ r.phase ≠ 0) &&
  (List.range K).all fun k => plan.all fun g =>
    decide (r.stop ≤ k*p + g.lo ∨ k*p + g.stop ≤ r.lo ∨
      (a.X r.cell = a.high g.box + k*a.u + ((r.m-1:Nat):Int)*a.u ∧
       a.Y r.cell = a.low g.box + k*a.u))

theorem sound (s : a.Solver w T wait p M plan) {read : Cell → Nat}
    (board : (orbit w T).symbols = read) (ok : r.check a plan p K read = true)
    (lo : r.lo ≤ i) (hi : i < r.stop) :
    a.AtCorner w (T+i) (p*r.m) r.cell r.phase ∧
    ¬ Good w (T+i) (p*r.m) (scale a.d r.m) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨hm,_,limit,off,phase,ink⟩,check⟩ := ok
  obtain ⟨g,mem,h₁,h₂⟩ := s.cover _ (Nat.mod_lt i s.phase.positive)
  have small : i/p < K := (Nat.div_lt_iff_lt_mul s.phase.positive).mpr
    (by rw [Nat.mul_comm];omega)
  have decomp := Nat.mod_add_div i p
  have swap : i/p*p = p*(i/p) := Nat.mul_comm _ _
  obtain left | right | ⟨x,y⟩ := check _ small g mem
  · omega
  · omega
  have edge : a.Edges w (T+i) (p*r.m) (a.X r.cell) (a.Y r.cell) := by
    rw [x,y,show T+i = T+i%p+p*(i/p) by omega]
    have base := (edges (a:=a) s.phase.positive (s.hulls g mem _ h₁ h₂)).later
      (fun t ht => s.tail.tr t (by omega)) (i/p)
    exact base.multiple (fun t ht => s.tail.tr t (by omega)) s.tail.pos s.phase.positive hm
  rw [← board] at phase
  exact ⟨⟨edge,off,(s.tail.unchanged off (by omega)).trans phase⟩,
    edge.blocked s.tail (by omega) off (fun h => ink (phase.symm.trans h))⟩

end Contact
end LastFailure.Diagonal
end AtlasFrontier
