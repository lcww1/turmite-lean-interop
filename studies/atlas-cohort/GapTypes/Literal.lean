import GapTypes.Partners

/-! A finite list of every physical cell where the two symbols differ.
It is enough to enumerate the wedge between the two path edges and
the strict diagonal bound before translating it to the requested copy. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
attribute [local irreducible] orbit
variable {a : Diagonal} {w : Word} {T E S p m j l r : Nat} {u : Cell} {H L : Int}

theorem Tail.literal (c : a.Tail w T E p) (lo : T ≤ S) (late : E ≤ S)
    (hm : 0 < m) (e : a.Edges w S (p*m) H L) :
    let v := scale a.d m
    Clash w S (p*m) v j (shift v j u) l r ↔
      (a.idle u ∧ a.X u ≤ H ∧ L ≤ a.Y u) ∧
      (orbit w T).symbols (shift v j u) = l ∧
      (orbit w T).symbols (shift v (j+1) u) = r ∧ l ≠ r := by
  let v := scale a.d m
  have aux (n : Nat) : a.Blocker w S p m n (shift v n u) ↔
      (a.idle u ∧ a.X u ≤ H ∧ L ≤ a.Y u) ∧ (orbit w T).symbols (shift v n u) ≠ 0 := by
    rw [c.blocker_iff lo late hm e]
    have still : a.idle (shift v n u) ↔ a.idle u := by unfold v; rw [a.scaled,a.line]
    have x : a.X (shift v n u) = a.X u + n*(m*a.u) := by
      unfold v;rw [a.scaled,a.dx,Int.natCast_mul,Int.mul_assoc]
    have y : a.Y (shift v n u) = a.Y u + n*(m*a.u) := by
      unfold v;rw [a.scaled,a.dy,Int.natCast_mul,Int.mul_assoc]
    rw [still,x,y]
    constructor
    · rintro ⟨off,ink,_,hx,hy⟩
      exact ⟨⟨off,by omega,by omega⟩,ink⟩
    rintro ⟨⟨off,hx,hy⟩,ink⟩
    obtain ⟨i,hi,top⟩ := e.right
    obtain ⟨k,hk,bottom⟩ := e.floor
    have xk := (c.inside (S+k) (by omega)).1
    have yk := (c.inside (S+k) (by omega)).2
    have fi := c.never (S+i) (by omega)
    have fk := c.never (S+k) (by omega)
    have q : a.Q u := by
      unfold idle at fi fk off
      exact ⟨by omega,by omega⟩
    refine ⟨off,ink,?_,by omega,by omega⟩
    unfold v; rw [a.scaled]; exact a.forward c.pos q _
  dsimp only
  rw [c.partners lo late hm,add_shift, Nat.add_comm 1 j,aux,aux]
  constructor
  · rintro ⟨hit,h⟩
    exact ⟨hit.elim And.left And.left,h⟩
  rintro ⟨hit,rfl,rfl,bad⟩
  refine ⟨?_,rfl,rfl,bad⟩
  by_cases left : (orbit w T).symbols (shift v j u) = 0
  · exact .inr ⟨hit,fun right => bad (left.trans right.symm)⟩
  exact .inl ⟨hit,left⟩

/-- Work at the physical site, retaining the copy index. In particular
the site may enter at different copy indices for different multipliers. -/
theorem Tail.physical (c : a.Tail w T E p) (lo : T ≤ S) (late : E ≤ S)
    (hm : 0 < m) (e : a.Edges w S (p*m) H L) (z : Cell) :
    let v := scale a.d m
    let d : Int := ((j*m:Nat):Int)*a.u
    Clash w S (p*m) v j z l r ↔
      (a.idle z ∧ a.X z ≤ H+d ∧ L+d ≤ a.Y z) ∧
      (orbit w T).symbols z = l ∧ (orbit w T).symbols (shift v 1 z) = r ∧ l ≠ r := by
  let v := scale a.d m
  obtain ⟨x,hx⟩ : ∃ x, shift v j x = z := ⟨back v j z,shift_back v j z⟩
  subst z
  dsimp only [v]
  have matchAt := c.literal (u:=x) (j:=j) (l:=l) (r:=r) lo late hm e
  dsimp only at matchAt
  rw [matchAt,add_shift,Nat.add_comm 1 j]
  suffices h : (a.idle x ∧ a.X x ≤ H ∧ L ≤ a.Y x) ↔
      a.idle (shift (scale a.d m) j x) ∧ a.X (shift (scale a.d m) j x) ≤ H+↑(j*m)*a.u ∧
      L+↑(j*m)*a.u ≤ a.Y (shift (scale a.d m) j x) from and_congr_left' h
  rw [a.scaled,a.line,a.dx,a.dy]
  exact and_congr_right' (and_congr (Int.add_le_add_iff_right _).symm
    (Int.add_le_add_iff_right _).symm)

end AtlasFrontier.LastFailure.Diagonal
