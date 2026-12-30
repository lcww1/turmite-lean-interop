module

public import TurmiteInterop.Corner

/-! A mixed ant's extreme sites can be recovered from a single snapshot.
Include both endpoints. Time T is included in the path, so the final
landing counts even if it has never been a departure. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
set_option autoImplicit false

def Reached (w : Word) (T : Nat) (z : Cell) :=
  ∃ i, i ≤ T ∧ pos w blank i = z

def Visible (s : State) (z : Cell) :=
  z = (0,0) ∨ z = s.cell ∨ s.symbols z ≠ 0

variable {w : Word} {T : Nat} {z : Cell} {sx sy : Bool} {R : Cell → Prop}

theorem visible_reached (h : Visible (walk w blank T) z) : Reached w T z := by
  rcases h with rfl|rfl|nonzero
  · exact ⟨0,Nat.zero_le _,rfl⟩
  · exact ⟨T,Nat.le_refl _,rfl⟩
  by_cases hit : ∃ i, i < T ∧ pos w blank i = z
  · obtain ⟨i,hi,eq⟩ := hit
    exact ⟨i,Nat.le_of_lt hi,eq⟩
  have zero : ∀ i, i ≤ T → ink w blank i z = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro le
      have ne : z ≠ (walk w blank i).cell := fun e => hit ⟨i,le,e.symm⟩
      simp only [ink,walk,step,ne,ite_false]
      exact ih (by omega)
  exact (nonzero (zero T (Nat.le_refl _))).elim

/-- No restriction on the location of either endpoint. -/
theorem Closed.history_iff (down : Closed sx sy R)
    (mix : ∃ i, i < w.turns.length ∧ letter w 0 ≠ letter w i) (T : Nat) :
    (∃ z, Reached w T z ∧ R z) ↔ ∃ z, Visible (walk w blank T) z ∧ R z := by
  constructor
  · rintro ⟨z,⟨i,le,rfl⟩,mem⟩
    by_cases origin : R (0,0)
    · exact ⟨_,Or.inl rfl,origin⟩
    by_cases last : R (pos w blank T)
    · exact ⟨_,Or.inr (Or.inl rfl),last⟩
    have lt : i < T := Nat.lt_of_le_of_ne le (fun e => last (e ▸ mem))
    obtain ⟨x,hx,bad⟩ := (down.hit_iff mix origin last).mp ⟨i,lt,mem⟩
    exact ⟨x,Or.inr (Or.inr bad),hx⟩
  · rintro ⟨z,seen,mem⟩
    exact ⟨z,visible_reached seen,mem⟩

def Beyond (sx sy : Bool) (z y : Cell) :=
  orient sx y.1 ≤ orient sx z.1 ∧ orient sy y.2 ≤ orient sy z.2

def Extreme (sx sy : Bool) (P : Cell → Prop) (z : Cell) :=
  P z ∧ ∀ y, P y → Beyond sx sy z y → y = z

theorem beyond_closed (sx sy : Bool) (z : Cell) : Closed sx sy (Beyond sx sy z) :=
  fun _ h _ x y => ⟨Int.le_trans x h.1,Int.le_trans y h.2⟩

/-- In any of the four coordinate orders the Pareto frontier of the
entire path is exactly that of the support with its two endpoints. -/
theorem extreme_iff (mix : ∃ i, i < w.turns.length ∧ letter w 0 ≠ letter w i)
    (T : Nat) (sx sy : Bool) (z : Cell) :
    Extreme sx sy (Reached w T) z ↔ Extreme sx sy (Visible (walk w blank T)) z := by
  have witness (y : Cell) (h : Reached w T y) :=
    ((beyond_closed sx sy y).history_iff mix T).mp ⟨y,h,Int.le_refl _,Int.le_refl _⟩
  constructor
  · rintro ⟨h,last⟩
    obtain ⟨x,v,d⟩ := witness z h
    exact ⟨last x (visible_reached v) d ▸ v,fun y g => last y (visible_reached g)⟩
  · rintro ⟨v,last⟩
    refine ⟨visible_reached v,?_⟩
    intro y g hy
    obtain ⟨x,u,hx⟩ := witness y g
    obtain rfl := last x u ⟨Int.le_trans hx.1 hy.1,Int.le_trans hx.2 hy.2⟩
    cases sx <;> cases sy <;> simp [Beyond,orient,Prod.ext_iff] at * <;> omega

end TurmiteInterop.Itinerary.Corner
