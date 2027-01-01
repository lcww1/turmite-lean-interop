import GapTypes.Single
import GapBlank.First

/-! A marked corner at the first failing multiplier pins the entire
intersection if this multiplier is interrupted and later comparisons pass.
This applies to any orientation admitted by the diagonal solver. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open GapBlank
open TurmiteInterop (Interrupted)
set_option autoImplicit false
attribute [local irreducible] orbit
variable {a : Diagonal} {w : Word} {T E S p m : Nat} {M : List Cell} {u z : Cell}

theorem Tail.pinned (c : a.Tail w T E p) (b : a.Boundary w T M)
    (lo : T ≤ S) (late : E ≤ S) (first : First w S p a.d m)
    (hit : Interrupted (Trial w p a.d m) S)
    (later : ∀ n, m ≤ n → Trial w p a.d n (S+p*n))
    (e : a.Edges w S (p*m) (a.X u) (a.Y u)) (mem : u ∈ M)
    (single : ∀ v ∈ M, a.X v ≤ a.X u → a.Y u ≤ a.Y v → v = u) (z : Cell) :
    (Shared w S p a.d z ↔ z = u) ∧ (Explains w S p a.d z ↔ z = u) := by
  have tr : Translation.Events w a.d p S := fun t ht => c.tr t (by omega)
  have eq := first_iff (z:=z) tr c.positive c.moves first later
  obtain ⟨off,nz⟩ := b.marked u mem
  have pass := later m (Nat.le_refl _)
  have one := fun j => c.sole_corner (j:=j) (z:=z) b lo late first.1 pass
    ⟨e,off,c.unchanged off lo⟩ nz single
  have h : Witness w S p a.d m z ↔ z = u := by
    constructor
    · rintro ⟨j,l,r,bad⟩
      exact ((one j).mp ((c.clash_iff lo late first.1 pass).mp bad).1).2
    intro same
    exact ⟨0,_,0,(c.clash_iff lo late first.1 pass).mpr
      ⟨(one 0).mpr ⟨rfl,same⟩,rfl,rfl⟩⟩
  exact ⟨⟨fun shared => h.mp (shared _ first.1 hit),
    fun fixed n pos interrupted => eq.mpr (h.mpr fixed) n pos interrupted.2.1⟩,eq.trans h⟩

theorem Edges.unique {H L H' L' : Int} (e : a.Edges w S p H L)
    (e' : a.Edges w S p H' L') : H = H' ∧ L = L' := by
  obtain ⟨i,hi,x⟩ := e.right
  obtain ⟨j,hj,y⟩ := e.floor
  obtain ⟨k,hk,r⟩ := e'.right
  obtain ⟨l,hl,s⟩ := e'.floor
  have a1 := e'.bounds i hi
  have a2 := e'.bounds j hj
  have a3 := e.bounds k hk
  have a4 := e.bounds l hl
  omega

/-- Compare two corners at the same base phase. The forward edge has
an additional displacement when the multiplier changes. The transverse
edge depends only on the elapsed number of base periods. -/
theorem corner_displacement {k n : Nat} (tr : Translation.Events w a.d p S)
    (hp : 0 < p) (pos : 0 < a.u) (hm : 0 < m) (hn : 0 < n)
    (e : a.Edges w S (p*m) (a.X u) (a.Y u))
    (f : a.Edges w (S+p*k) (p*n) (a.X z) (a.Y z)) :
    a.X z = a.X u + ((k : Int) + n - m)*a.u ∧ a.Y z = a.Y u + k*a.u ∧
      (z = shift a.d k u ↔ m = n) := by
  obtain ⟨B,h⟩ := hull_exists w S hp
  have g := edges (a:=a) hp h
  have b := e.unique (g.multiple tr pos hp hm)
  have c := f.unique ((g.later tr k).multiple (fun t ht => tr t (by omega)) pos hp hn)
  have bx := b.1
  have cx := c.1
  rw [Int.natCast_sub hm,Int.natCast_one,Int.sub_mul,Int.one_mul] at bx
  rw [Int.natCast_sub hn,Int.natCast_one,Int.sub_mul,Int.one_mul] at cx
  have x : a.X z = a.X u + ((k : Int) + n - m)*a.u := by
    rw [Int.sub_mul,Int.add_mul];omega
  have y : a.Y z = a.Y u + k*a.u := by omega
  refine ⟨x,y,?_⟩
  constructor
  · intro eq
    rw [eq,dx] at x
    have eq' : ((k : Int) + n - m)*a.u = k*a.u := by omega
    have := Int.eq_of_mul_eq_mul_right (by omega) eq'
    omega
  rintro rfl
  exact coords (a:=a) (by rw [dx,x,Int.add_sub_cancel]) (by rw [dy,y])

end AtlasFrontier.LastFailure.Diagonal
