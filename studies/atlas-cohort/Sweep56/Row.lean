import Sweep56.Trace
import TurmiteInterop.CornerRow

/-! The actual arrivals, including all the returns to previously visited cells.
Indices here count moves after 58,732,215. -/
namespace AtlasFrontier.SwitchGuard.Row56
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
attribute [local irreducible] walk

def times : List Nat := [1,2,5,6,25,26,29,30,49,50,53,54,73,74,77]
def col (i : Nat) : Int := -309 - ((times.filter fun n => n ≤ i).length : Int)
def tip (i : Nat) : Cell := (col i,602)
abbrev upperSite : Cell := (-309,602)
abbrev lowerSite : Cell := (-324,601)
abbrev seen (i : Nat) := Reached word (58732215+i)
def entry (i : Nat) : Cell := (atIndex (3+i)).1

/-- The minimum on the top row can only change at a witnessed landing.
The previous minimum is retained on all other moves. -/
def Fits (i : Nat) (p : Cell) : Prop :=
  -324 ≤ col (i+1) ∧ (col (i+1) = -324 ↔ i+1 = 77) ∧
  -324 ≤ p.1 ∧ p.1 ≤ -309 ∧ 600 ≤ p.2 ∧ p.2 ≤ 602 ∧
  (p.2 = 602 → col (i+1) ≤ p.1) ∧
  (if i+1 ∈ times then col (i+1) = col i - 1 ∧ p = tip (i+1)
   else col (i+1) = col i)

instance (i : Nat) (p : Cell) : Decidable (Fits i p) := by unfold Fits; infer_instance

theorem steps :
    times.length = 15 ∧ times.Pairwise (· < ·) ∧
    ((List.range 77).all fun i => decide (Fits i (entry (i+1)))) = true :=
  by decide +kernel

theorem step_spec (tr : Exact) (i : Nat) (hi : i < 77) :
    Fits i (pos word blank (58732215+(i+1))) := by
  have hit := congrArg Prod.fst (tr (3+(i+1)) (by omega))
  change pos word blank (58732212+(3+(i+1))) = entry (i+1) at hit
  rw [← Nat.add_assoc] at hit
  rw [show pos word blank (58732215+(i+1)) = entry (i+1) from hit]
  exact of_decide_eq_true (List.all_eq_true.mp steps.2.2 i (List.mem_range.mpr hi))

def Start : Prop :=
  Extreme false true (seen 0) upperSite ∧ Extreme false true (seen 0) lowerSite ∧
  seen 0 (-522,271)

private theorem extend {i j : Nat} (le : i ≤ j) (z : Cell) (h : seen i z) : seen j z := by
  obtain ⟨t,u,v⟩ := h
  exact ⟨t,by omega,v⟩

theorem bounds (tr : Exact) (i : Nat) (hi : i ≤ 77) :
    -324 ≤ col i ∧ col i ≤ -309 ∧ (col i = -324 ↔ i = 77) ∧
      ∀ j, j ≤ i → col i ≤ col j := by
  induction i with
  | zero =>
    refine ⟨by decide,by decide,by decide,?_⟩
    intro j hj
    have h : j = 0 := by omega
    rw [h]; exact Int.le_refl _
  | succ i ih =>
    obtain ⟨a,b,_,_,_,_,_,d⟩ := step_spec tr i hi
    have e : col (i+1) ≤ col i := by split at d <;> grind
    obtain ⟨_,past,_,prev⟩ := ih (by omega)
    refine ⟨a,by omega,b,?_⟩
    intro j hj
    by_cases k : j ≤ i
    · exact Int.le_trans e (prev j k)
    · have h : j = i+1 := by omega
      rw [h]; exact Int.le_refl _

theorem reached (start : Start) (tr : Exact) (i : Nat) (hi : i ≤ 77) :
    seen i (tip i) := by
  induction i with
  | zero => exact start.1.1
  | succ i ih =>
    obtain ⟨_,_,_,_,_,_,_,d⟩ := step_spec tr i hi
    split at d
    · exact ⟨_,Nat.le_refl _,d.2⟩
    · rw [tip,d]
      exact extend (Nat.le_succ _) _ (ih (by omega))

theorem region (tr : Exact) (i : Nat) (hi : i ≤ 77) (p : Cell) (h : seen i p) :
    seen 0 p ∨ (-324 ≤ p.1 ∧ p.1 ≤ -309 ∧ 600 ≤ p.2 ∧ p.2 ≤ 602 ∧
      (p.2 = 602 → col i ≤ p.1)) := by
  obtain ⟨t,ht,rfl⟩ := h
  by_cases early : t ≤ 58732215
  · exact .inl ⟨_,early,rfl⟩
  obtain ⟨j,jt⟩ : ∃ j, t = 58732215+(j+1) := ⟨t-58732216,by omega⟩
  subst t
  obtain ⟨_,_,a,b,c,d,e,_⟩ := step_spec tr j (by omega)
  exact .inr ⟨a,b,c,d,fun r => Int.le_trans
    ((bounds tr i hi).2.2.2 (j+1) (by omega)) (e r)⟩

def fixed (z : Cell) :=
  Extreme false true (seen 0) z ∧ z ≠ upperSite ∧ z ≠ lowerSite

theorem front (start : Start) (tr : Exact) (i : Nat) (hi : i ≤ 77) (z : Cell) :
    Extreme false true (seen i) z ↔
    z = tip i ∨ (z = lowerSite ∧ i < 77) ∨ fixed z := by
  obtain ⟨l,r,edge,_⟩ := bounds tr i hi
  have cover (p : Cell) (h : seen i p) :
      seen 0 p ∨ Beyond false true p lowerSite ∨ Beyond false true p (tip i) := by
    rcases region tr i hi p h with past | ⟨lo,_,_,y,f⟩
    · exact .inl past
    right
    by_cases high : p.2 = 602
    · exact .inr ⟨f high,by simp [tip,orient,high]⟩
    · left
      exact ⟨lo,by simp [orient]; omega⟩
  rw [Extreme.row_iff (m := tip i) start.1 start.2.1 (by decide) l r rfl
    (extend (Nat.zero_le i)) (reached start tr i hi) cover]
  have endAt : orient false lowerSite.1 < orient false (tip i).1 ↔ i < 77 := by
    change -324 < col i ↔ _
    omega
  rw [endAt]
  unfold fixed
  have ne : lowerSite ≠ upperSite := by decide
  have b := start.2.1
  grind

theorem other (start : Start) (tr : Exact) (i : Nat) (hi : i ≤ 77)
    (sx sy : Bool) (side : ¬ (sx = false ∧ sy = true)) (z : Cell) :
    Extreme sx sy (seen i) z ↔ Extreme sx sy (seen 0) z := by
  apply Extreme.covered_iff (extend (Nat.zero_le i))
  intro p hp
  rcases region tr i hi p hp with past|⟨a,b,c,d,_⟩
  · exact ⟨p,past,Int.le_refl _,Int.le_refl _⟩
  cases sx <;> cases sy
  · exact ⟨_,start.2.2,by simp [Beyond,orient]; omega⟩
  · contradiction
  · have zero : seen 0 (0,0) := ⟨0,by decide,by rw [pos,walk]; rfl⟩
    exact ⟨_,zero,by simp [Beyond,orient]; omega⟩
  · exact ⟨_,start.1.1,by simp [Beyond,orient]; omega⟩

end AtlasFrontier.SwitchGuard.Row56
