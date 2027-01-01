import Five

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

end AtlasFrontier.LastFailure.Diagonal

namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
open LastFailure.Diagonal
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def decode (k : Nat) : Cell := (-70 - (k%50 : Nat),39 + ((k/50 : Nat) : Int))

def wedge (x : Int) (m : Nat) (u : Cell) : Bool :=
  decide (u.1 ≤ x ∧ 74-5*(m:Int) ≤ u.2 ∧ 7*u.2 - 5*u.1 < 873)

def region (x : Int) (m : Nat) :=
  ((List.range 1800).map decode).filter (wedge x m)

theorem in_region {i m : Nat} (hm : m ∈ [3,4,5,6,7]) (u : Cell) :
    u ∈ region (east i) m ↔
    axis.idle u ∧ axis.X u ≤ -483+((m-1:Nat):Int)*35 ∧ -5*east i ≤ axis.Y u := by
  have cap : east i ≤ -70 := by unfold east;split <;> (try split) <;> decide
  have lim : 3 ≤ m ∧ m ≤ 7 := by simp at hm;omega
  simp only [region,List.mem_filter,List.mem_map,List.mem_range,wedge,decide_eq_true_eq]
  change (_ ∧ _) ↔ (-873 < -u.2*7 - -u.1*5 ∧ -u.2*7 ≤ _ ∧ _ ≤ -u.1*5)
  constructor
  · rintro ⟨_,a,b,c⟩;omega
  rintro h
  let k := (-70-u.1).toNat+50*(u.2-39).toNat
  refine ⟨⟨k,by unfold k;omega,?_⟩,by omega⟩
  simp only [decode,Prod.ext_iff,k];omega

theorem unique_region (x : Int) (m : Nat) : (region x m).Nodup := by
  apply List.Pairwise.filter
  apply List.Pairwise.map _ _ (List.nodup_range (n:=1800))
  intro a b ne e
  simp only [decode,Prod.mk.injEq] at e
  omega

def readAt (m j : Nat) (u : Cell) :=
  grid.read at905365.board (shift (scale axis.d m) j u)

def clashes (x : Int) (m j : Nat) :=
  ((region x m).filter fun u => readAt m j u != readAt m (j+1) u).map
    (shift (scale axis.d m) j)

theorem unique_clashes (x : Int) (m j : Nat) : (clashes x m j).Nodup := by
  apply List.Pairwise.map _ _ (List.Pairwise.filter _ (unique_region x m))
  intro a b ne e
  exact ne (by simpa using congrArg (back (scale axis.d m) j) e)

theorem enumerates {i m : Nat} (lo : 3016 ≤ i) (hi : i < 3048)
    (hm : m ∈ [3,4,5,6,7]) (j : Nat) (z : Cell) :
    z ∈ clashes (east i) m j ↔
    ∃ l r, Clash band.word (905365+i) (610*m) (scale axis.d m) j z l r := by
  have pos : 0 < m := by simp at hm;omega
  let u := back (scale axis.d m) j z
  have hx := shift_back (scale axis.d m) j z
  have base : z ∈ clashes (east i) m j ↔
      u ∈ region (east i) m ∧ readAt m j u ≠ readAt m (j+1) u := by
    simp only [clashes,List.mem_map,List.mem_filter,bne_iff_ne]
    constructor
    · rintro ⟨v,h,rfl⟩;simpa [u] using h
    exact fun h => ⟨u,h,hx⟩
  rw [base,in_region hm]
  have lit (l r : Nat) := solver.tail.literal (l:=l) (r:=r) (u:=u) (j:=j)
    (by omega) (by omega) pos (box_edges lo hi pos)
  have atU : shift (scale axis.d m) j u = z := hx
  simp only [(Comparison.state_at seg905365).2.2] at lit
  rw [← atU]
  constructor
  · exact fun h => ⟨_,_,(lit _ _).mpr ⟨h.1,rfl,rfl,h.2⟩⟩
  rintro ⟨l,r,h⟩
  obtain ⟨mem,rfl,rfl,bad⟩ := (lit _ _).mp h
  exact ⟨mem,bad⟩

end AtlasFrontier.Five
