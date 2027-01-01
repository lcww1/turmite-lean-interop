import Ten.Geometry
import GapTypes.Literal

/-! A complete physical clash list from a single entrance board.
The bounds L and H are the west and north edges of the one-period box.
For multiplier m only the north edge changes. Copy j then moves both
edges by 2jm. Every comparison outside x ≤ 136 faces two zeroes. -/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR
open TurmiteInterop.Itinerary (scale)
open LastFailure.Diagonal TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def triangle (L H : Int) : List Cell :=
  (List.range (min (137-L) (H+188-L)).toNat).flatMap fun (a : Nat) =>
    (List.range (H+188-L-a).toNat).map fun (b : Nat) => (L+a,H-b)

theorem mem_triangle (L H : Int) (z : Cell) :
    z ∈ triangle L H ↔ L ≤ z.1 ∧ z.1 ≤ 136 ∧ z.2 ≤ H ∧ z.1 - z.2 ≤ 187 := by
  simp only [triangle,List.mem_flatMap,List.mem_range,List.mem_map,Prod.ext_iff]
  constructor
  · rintro ⟨a,ha,b,hb,ea,eb⟩
    omega
  intro h
  refine ⟨(z.1-L).toNat,by omega,(H-z.2).toNat,by omega,by omega,by omega⟩

theorem unique_triangle (L H : Int) : (triangle L H).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.Pairwise.map _ _ List.nodup_range
    intro b c ne e
    simp only [Prod.mk.injEq] at e
    omega
  apply List.Pairwise.imp _ List.nodup_range
  intro a b ne x hx y hy he
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  simp only [Prod.mk.injEq] at he
  omega

def column (r : Nat) : Int := if r < 2 then 101 else 102
def height (r : Nat) : Int := if r < 28 then -89 else if r < 94 then -88 else -87
def box (i : Nat) : Cell :=
  (column (i%172) + ((i/172:Nat):Int)*2, height (i%172) + ((i/172:Nat):Int)*2)

theorem columns (i : Nat) : 101 ≤ (box i).1 := by
  simp only [box,column]
  split <;> omega

def top (c : Cell) (m : Nat) : Int := c.2 + ((m-1:Nat):Int)*2
def ink (z : Cell) := grid.read at9620165.board z
def next (m : Nat) (z : Cell) := shift (scale axis.d m) 1 z

def hits (c : Cell) (m j : Nat) : List Cell :=
  let offset : Int := ((j*m:Nat):Int)*2
  (triangle (c.1+offset) (top c m+offset)).filter fun z => ink z != ink (next m z)

def pairs (c : Cell) (m : Nat) : List (Nat × Cell) :=
  (List.range (17/m+1)).flatMap fun j => (hits c m j).map fun z => (j,z)

theorem unique_pairs (c : Cell) (m : Nat) : (pairs c m).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.Pairwise.map _ _ (List.Pairwise.filter _ (unique_triangle _ _))
    intro a b ne e
    exact ne (congrArg Prod.snd e)
  apply List.Pairwise.imp _ List.nodup_range
  intro a b ne x hx y hy he
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  exact ne (congrArg Prod.fst he)

theorem mem_pairs {i m j : Nat} (hm : 0 < m) (z : Cell) :
    (j,z) ∈ pairs (box i) m ↔ z ∈ hits (box i) m j := by
  simp only [pairs,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,h,rfl,rfl⟩
    exact h
  intro h
  obtain ⟨low,east,_⟩ := (mem_triangle _ _ _).mp (List.mem_filter.mp h).1
  have := columns i
  have hj : j*m ≤ 17 := by omega
  exact ⟨j,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm).mpr hj),z,h,rfl,rfl⟩

theorem after_frame (z : Cell) (hi : 136 < z.1) : ink z = 0 := by
  unfold ink Frame.read
  apply ite_eq_right
  intro mem
  have : z.1 < -214 + 351 := mem.2.1
  omega

theorem axes {i m : Nat} (hm : 0 < m)
    (s : axis.Solver band.word 9620165 0 172 marks plan) :
    axis.Edges band.word (9620165+i) (172*m) (top (box i) m) (box i).1 := by
  have bands : ((List.range 172).all fun r => plan.all fun g =>
      decide (g.stop ≤ r ∨ r < g.lo ∨
        (axis.high g.box = height r ∧ axis.low g.box = column r))) = true := by decide +kernel
  have small := Nat.mod_lt i (by decide : 0 < 172)
  obtain ⟨g,hg,h₁,h₂⟩ := s.cover _ small
  have eq := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp bands _ (List.mem_range.mpr small)) _ hg)
  obtain ⟨a,b⟩ := (eq.resolve_left (by omega)).resolve_left (by omega)
  have e := (edges (a:=axis) s.phase.positive (s.hulls _ hg _ h₁ h₂)).later
    (fun t ht => s.tail.tr t (by omega)) (i/172)
  rw [Nat.add_assoc,Nat.mod_add_div,a,b] at e
  exact e.multiple (fun t ht => s.tail.tr t (by omega)) s.tail.pos s.phase.positive hm


/-- Exactly the physical cells in the literal tight comparison, with
their copy indices. Reads can run in either direction, including 0 to 1. -/
theorem literal {i m j l r : Nat} (hm : 0 < m)
    (s : axis.Solver band.word 9620165 0 172 marks plan)
    (seg : grid.Segment (ant band) initial at9620165 9620165) (z : Cell) :
    Clash band.word (9620165+i) (172*m) (scale axis.d m) j z l r ↔
      (j,z) ∈ pairs (box i) m ∧ ink z = l ∧ ink (next m z) = r := by
  have h := s.tail.physical (j:=j) (l:=l) (r:=r) (by omega) (by omega) hm
    (axes (i:=i) hm s) z
  dsimp only at h
  rw [h,(Comparison.state_at seg).2.2,mem_pairs hm]
  simp only [hits,List.mem_filter,mem_triangle,bne_iff_ne]
  have ex : axis.X z = z.2 := Int.mul_one _
  have ey : axis.Y z = z.1 := Int.mul_one _
  unfold idle
  rw [ex,ey]
  change ((-188 < z.2-z.1 ∧ z.2 ≤ top (box i) m + ↑(j*m)*2 ∧
      (box i).1 + ↑(j*m)*2 ≤ z.1) ∧ ink z = l ∧ ink (next m z) = r ∧ l ≠ r) ↔ _
  constructor
  · rintro ⟨⟨a,b,c⟩,rfl,rfl,ne⟩
    have cap : z.1 ≤ 136 := by
      apply Classical.byContradiction; intro hn; have big : 136 < z.1 := by omega
      have right : 136 < (next m z).1 := by
        change 136 < z.1 + 1*((m:Int)*2)
        omega
      exact ne ((after_frame z big).trans (after_frame _ right).symm)
    exact ⟨⟨⟨c,cap,b,by omega⟩,ne⟩,rfl,rfl⟩
  rintro ⟨⟨⟨a,_,b,c⟩,ne⟩,rfl,rfl⟩
  exact ⟨⟨by omega,b,a⟩,rfl,rfl,ne⟩

end AtlasFrontier.Ten
