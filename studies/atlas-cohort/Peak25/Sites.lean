import Peak25.Edges

/-! Resolve the physical witnesses from the extremal list. Across all
four peaks only four additional, nonextremal symbols can matter. -/
namespace AtlasFrontier.LastFailure.Peak25
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
attribute [local irreducible] orbit

def inner : List Cell := [(-536,-42),(-538,-44),(-540,-46),(-542,-48)]
def extra (T : Nat) := ∀ z ∈ inner, (orbit band.word T).symbols z ≠ 0
def points : List Cell :=
  [(-536,-42),(-537,-42),(-538,-43),(-538,-44),(-539,-44),
   (-540,-46),(-541,-46),(-542,-47),(-542,-48)]

/-- The tiny rectangle from a dominating extreme e to the active tip u
has at most two rows and two columns. -/
def small (u e : Cell) := At u e →
  u.1 ≤ -e.2+1 ∧ -e.1 ≤ u.2+1 ∧ e ∈ points ∧
  (-e.1 > u.2 → (e.1+1,e.2) ∈ points) ∧ (-e.2 < u.1 → (e.1,e.2-1) ∈ points) ∧
  (-e.1 > u.2 → -e.2 < u.1 → (e.1+1,e.2-1) ∈ points)

set_option synthInstance.maxSize 20000 in
instance (u e : Cell) : Decidable (small u e) := by
  unfold small At
  infer_instance

theorem cells_checked :
    (tips.all fun u => marks.all fun e => decide (small u e)) = true ∧
    (points.all fun z => decide (axis.idle z ∧ axis.Q z ∧ (z ∈ marks ∨ z ∈ inner))) = true :=
  by decide +kernel

variable {T i : Nat} (c : ArrivalWithMarks T)

theorem bounded {u e z : Cell} (ht : u ∈ tips) (he : e ∈ marks)
    (a : At u z) (x : axis.X e ≤ axis.X z) (y : axis.Y z ≤ axis.Y e) : z ∈ points := by
  have cover : small u e := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp cells_checked.1 u ht) e he)
  obtain ⟨p,q,r,s,t,b⟩ := cover ⟨Int.le_trans x a.1,Int.le_trans a.2 y⟩
  obtain ⟨h,k⟩ := a
  simp [axis,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
    Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy] at h k x y
  by_cases l : z.1 = e.1 <;> by_cases d : z.2 = e.2
  · rwa [show z = e by exact Prod.ext l d]
  · rw [show z = (e.1,e.2-1) by exact Prod.ext l (by dsimp;omega)]
    exact t (by omega)
  · rw [show z = (e.1+1,e.2) by exact Prod.ext (by dsimp;omega) d]
    exact s (by omega)
  · rw [show z = (e.1+1,e.2-1) by exact Prod.ext (by dsimp;omega) (by dsimp;omega)]
    exact b (by omega) (by omega)

def common (i : Nat) := points.filter fun z => decide (At (tip i) z)

include c

theorem possible (h : Peak i) (z : Cell) :
    Hit T i 62 z ↔ z ∈ common i ∧ (orbit band.word T).symbols z ≠ 0 := by
  rw [match_iff c h,common,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨off,nz,q,atTip⟩
    obtain ⟨e,mem,x,y⟩ := c.exterior.dominates z q off nz
    exact ⟨⟨bounded (found h).1 mem atTip x y,atTip⟩,nz⟩
  rintro ⟨⟨mem,atTip⟩,nz⟩
  obtain ⟨a,b,_⟩ := of_decide_eq_true (List.all_eq_true.mp cells_checked.2 z mem)
  exact ⟨a,nz,b,atTip⟩

theorem exact_sites (ex : extra T) (h : Peak i) (z : Cell) :
    (Shared T i z ↔ z ∈ common i) ∧ (AllFailed T i z ↔ z ∈ common i) := by
  have ink (mem : z ∈ common i) : (orbit band.word T).symbols z ≠ 0 := by
    have p := (List.mem_filter.mp mem).1
    rcases (of_decide_eq_true (List.all_eq_true.mp cells_checked.2 z p)).2.2 with m|m
    · exact (c.exterior.marked z m).2
    · exact ex z m
  have eq : Hit T i 62 z ↔ z ∈ common i :=
    (possible c h z).trans ⟨And.left,fun mem => ⟨mem,ink mem⟩⟩
  exact ⟨(collapse c h z).1.trans eq,(collapse c h z).2.trans eq⟩

end AtlasFrontier.LastFailure.Peak25
