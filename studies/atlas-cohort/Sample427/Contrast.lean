import Sample427.Corners
import Sample418.Link

/-! Both peaks select the south-east corner, although the two walks
drift in opposite directions. Neither ant visits the selected corner
after its observational onset. -/
namespace AtlasFrontier.Sample427
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] orbit

def SE (w : Word) (S q : Nat) (z : Cell) :=
  (∀ t, t < q → (orbit w (S+t)).cell.1 ≤ z.1 ∧ z.2 ≤ (orbit w (S+t)).cell.2) ∧
  (∃ t, t < q ∧ (orbit w (S+t)).cell.1 = z.1) ∧
  (∃ t, t < q ∧ (orbit w (S+t)).cell.2 = z.2)

variable {i : Nat}

section
open Sample418.Corners Short3000.LLRLRRLRLLLRR

theorem positive (h : Peak i) :
    SE band.word (2855905+i) (224*(ceiling i+1)) (corner i) ∧
    ∀ t, 2855905 ≤ t → (orbit band.word t).cell ≠ corner i := by
  have e := edges Sample418.source224 h
  have x (z : Cell) : axis.X z = z.1 := by change z.1*1 = _;simp
  have y (z : Cell) : axis.Y z = z.2 := by change z.2*1 = _;simp
  obtain ⟨a,b,g⟩ := e
  simp only [x,y] at a b g
  refine ⟨⟨a,b,g⟩,?_⟩
  have mark : corner i ∈ marks := by unfold corner;repeat first | decide | split
  intro t ht eq
  exact Sample418.source224.solver.tail.never t ht
    (eq.symm ▸ (Sample418.source224.solver.boundary.marked _ mark).1)

/-- At all four phases the first failing multiplier changes from
19 to 24. Three periods of drift alone do not account for the jump. -/
theorem jump (h : 1285 ≤ i ∧ i < 1289) :
    ceiling i+1 = 19 ∧ ceiling (i+224*3)+1 = 24 ∧
    corner (i+224*3) ≠ shift (2,2) 3 (corner i) ∧
    corner (i+224*3) = shift (16,6) 1 (corner i) := by
  have h1 : Peak i := .inl h
  have h2 : Peak (i+224*3) := .inr (.inl (by omega))
  have m : ceiling i+1 = 19 := by unfold ceiling;grind only
  have n : ceiling (i+224*3)+1 = 24 := by unfold ceiling;grind only
  have f := edges Sample418.source224 h2
  rw [← Nat.add_assoc] at f
  have law := Diagonal.corner_displacement (k:=3) (tr Sample418.source224 i)
    (by decide) Sample418.source224.solver.tail.pos (by omega) (by omega)
    (edges Sample418.source224 h1) f
  refine ⟨m,n,fun same => ?_,?_⟩
  · have := law.2.2.mp same;omega
  rw [corner,corner,ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
  decide

end

section
open Corners Short3500.LLRLRRLLLRLRR

theorem negative (c : Facts) (h : Peak i) :
    SE band.word (3242097+i) (232*24) (corner i) ∧
    ∀ t, 3242097 ≤ t → (orbit band.word t).cell ≠ corner i := by
  have e := edges c h
  have x (z : Cell) : axis.X z = -z.2 := by change -z.2*1 = _;simp
  have y (z : Cell) : axis.Y z = -z.1 := by change -z.1*1 = _;simp
  obtain ⟨a,b,g⟩ := e
  simp only [x,y] at a b g
  refine ⟨⟨fun t ht => ?_,?_,?_⟩,?_⟩
  · have := a t ht;omega
  · obtain ⟨t,ht,k⟩ := g;exact ⟨t,ht,by omega⟩
  · obtain ⟨t,ht,k⟩ := b;exact ⟨t,ht,by omega⟩
  have mark : corner i ∈ marks := by unfold corner;split <;> decide
  intro t ht eq
  exact c.solver.tail.never t ht (eq.symm ▸ (c.solver.boundary.marked _ mark).1)

end
end AtlasFrontier.Sample427
