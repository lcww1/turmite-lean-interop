import GapTypes.Single

/-! A test of all four corners in every copy. Under the next-pass
hypothesis it reduces to one digit, but that digit may miss a failure. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit

/-- Upper or lower extreme in each oriented coordinate. Inside the
tight departure box this is exactly membership of its four corners. -/
def Corner (a : Diagonal) (w : Word) (S q : Nat) (u : Cell) :=
  ((∀ i, i < q → a.X (orbit w (S+i)).cell ≤ a.X u) ∨
   (∀ i, i < q → a.X u ≤ a.X (orbit w (S+i)).cell)) ∧
  ((∀ i, i < q → a.Y (orbit w (S+i)).cell ≤ a.Y u) ∨
   (∀ i, i < q → a.Y u ≤ a.Y (orbit w (S+i)).cell))

def CornerHit (a : Diagonal) (w : Word) (S q : Nat) (v : Cell) :=
  ∃ j u l r, a.Corner w S q u ∧ Clash w S q v j (shift v j u) l r

/-- Of the four corners in every copy, only the high-X low-Y tip of
the first box can disagree if the next test one lag later succeeds. -/
theorem Tail.tip_iff {a : Diagonal} {w : Word} {T E S p m : Nat} {z : Cell}
    (c : a.Tail w T E p) (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m)
    (next : Good w (S+p*m) (p*m) (scale a.d m))
    (e : a.Edges w S (p*m) (a.X z) (a.Y z)) :
    a.CornerHit w S (p*m) (scale a.d m) ↔
      a.idle z ∧ (orbit w T).symbols z ≠ 0 := by
  constructor
  · rintro ⟨j,u,l,r,⟨first,second⟩,clash⟩
    have mark := ((c.clash_iff lo late hm next).mp clash).1
    have zero : j = 0 := by
      apply Classical.byContradiction
      intro pos
      exact c.no_later lo late hm next (by omega) mark
    subst j
    rw [shift_zero] at mark
    obtain ⟨off,nz,_,x,y⟩ := (c.blocker_iff lo late hm e).mp mark
    simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at x y
    obtain ⟨i,hi,top⟩ := e.right
    obtain ⟨k,hk,bottom⟩ := e.floor
    have readI := c.never (S+i) (by omega)
    have readK := c.never (S+k) (by omega)
    unfold idle at off readI readK
    have xu : a.X u = a.X z := by
      rcases first with h|h
      · have := h i hi; omega
      have := h k hk; omega
    have yu : a.Y u = a.Y z := by
      rcases second with h|h
      · have := h i hi; omega
      have := h k hk; omega
    rw [← coords xu yu]
    exact ⟨off,nz⟩
  rintro ⟨off,ink⟩
  refine ⟨0,z,(orbit w S).symbols z,0,⟨Or.inl (fun i h => (e.bounds i h).1),
    Or.inr (fun i h => (e.bounds i h).2)⟩,?_⟩
  rw [shift_zero,c.clash_iff lo late hm next,c.blocker_iff lo late hm e]
  exact ⟨⟨off,ink,e.quadrant c late,by simp⟩,rfl,rfl⟩

end AtlasFrontier.LastFailure.Diagonal
