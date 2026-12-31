module

public import TurmiteInterop.CornerReplacement

/-! A single step can displace at most two pairs of a corner order and a
site, even when counting all four orders together. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {w : Word} {sx sy u v : Bool} {t : Nat} {z y : Cell}

/-- An extreme after a step was either the landing or already extreme
before the step. A return cannot create a new extreme. -/
theorem Extreme.old_or_new (e : Extreme sx sy (Reached w (t+1)) y) :
    (y = pos w blank (t+1) ∧ ¬ Reached w t y) ∨ Extreme sx sy (Reached w t) y := by
  by_cases prior : Reached w t y
  · refine Or.inr ⟨prior,?_⟩
    rintro _ ⟨i,h,rfl⟩ b
    exact e.2 _ ⟨i,by omega,rfl⟩ b
  obtain ⟨i,h,rfl⟩ := e.1
  have later : ¬ i ≤ t := fun le => prior ⟨i,le,rfl⟩
  exact Or.inl ⟨by rw [show i = t+1 by omega],prior⟩

private theorem uncovered_at (fresh : ¬ Reached w t (pos w blank (t+1)))
    (ext : Extreme sx sy (Reached w (t+1)) (pos w blank (t+1))) (hy : Reached w t y) :
    ¬ Beyond sx sy (pos w blank (t+1)) y := by
  have later : Reached w (t+1) y := by
    obtain ⟨i,h,e⟩ := hy
    exact ⟨i,by omega,e⟩
  intro cmp
  exact fresh ((ext.2 y later cmp) ▸ hy)

/-- In any corner order that loses an extreme, no old point dominates
the landing, including the departure site. -/
theorem Extreme.uncovered (a : Extreme sx sy (Reached w t) z)
    (loss : ¬ Extreme sx sy (Reached w (t+1)) z) (hy : Reached w t y) :
    ¬ Beyond sx sy (pos w blank (t+1)) y :=
  uncovered_at (a.replacement loss).1 (a.replacement loss).2 hy

/-- A step displacing a site elsewhere can add the landing to only
one frontier. The other three orders have an old competitor. -/
theorem Extreme.only_entry (a : Extreme sx sy (Reached w t) z)
    (off : pos w blank t ≠ z) (loss : ¬ Extreme sx sy (Reached w (t+1)) z)
    (b : Extreme u v (Reached w (t+1)) (pos w blank (t+1))) :
    u = sx ∧ v = sy := by
  have fresh := (a.replacement loss).1
  have first := uncovered_at fresh b (show Reached w t (pos w blank t) from ⟨t,Nat.le_refl _,rfl⟩)
  have second := uncovered_at fresh b a.1
  have entry := (a.away_iff off).mp loss
  cases sx <;> cases sy <;> cases u <;> cases v <;>
    simp [Beyond,orient,ColumnEntry,RowEntry] at first second entry ⊢ <;> omega

/-- A loss from elsewhere fixes the order for every simultaneous loss. -/
theorem Extreme.only_order (a : Extreme sx sy (Reached w t) z)
    (off : pos w blank t ≠ z) (loss : ¬ Extreme sx sy (Reached w (t+1)) z)
    (b : Extreme u v (Reached w t) y) (other : ¬ Extreme u v (Reached w (t+1)) y) :
    u = sx ∧ v = sy :=
  a.only_entry off loss (b.replacement other).2

/-- In a step with a loss from elsewhere, the other three frontiers
are entirely unchanged, including any possible additions. -/
theorem Extreme.unchanged (a : Extreme sx sy (Reached w t) z)
    (off : pos w blank t ≠ z) (loss : ¬ Extreme sx sy (Reached w (t+1)) z)
    (different : ¬ (u = sx ∧ v = sy)) (p : Cell) :
    Extreme u v (Reached w (t+1)) p ↔ Extreme u v (Reached w t) p := by
  constructor
  · intro e
    rcases e.old_or_new with ⟨rfl,_⟩|old
    · exact False.elim (different (a.only_entry off loss e))
    · exact old
  · intro e
    exact Classical.byContradiction fun gone => different (a.only_order off loss e gone)

private theorem turns {p : Cell} (h : Side) (r : Rotor)
    (left : Beyond sx sy (neighbour p h) (neighbour (neighbour p h) (Parity.turn r h)))
    (right : Beyond u v (neighbour p h) (neighbour (neighbour p h) (Parity.turn r h)))
    (a : ¬ Beyond sx sy (neighbour p h) p) (b : ¬ Beyond u v (neighbour p h) p) :
    u = sx ∧ v = sy := by
  cases h <;> cases r <;> cases sx <;> cases sy <;> cases u <;> cases v <;>
    simp [Beyond,orient,neighbour,Parity.turn,Parity.turnLeft,Parity.turnRight] at left right a b ⊢ <;>
    omega

/-- After the initial step there is at most one losing corner. At a
departure the preceding point rules out one of the forward orders. -/
theorem Extreme.unique_order (a : Extreme sx sy (Reached w t) z)
    (loss : ¬ Extreme sx sy (Reached w (t+1)) z) (later : 0 < t)
    (b : Extreme u v (Reached w t) y) (other : ¬ Extreme u v (Reached w (t+1)) y) :
    u = sx ∧ v = sy := by
  by_cases first : pos w blank t = z
  case neg => exact a.only_order first loss b other
  subst z
  by_cases second : pos w blank t = y
  case neg =>
    obtain ⟨rfl,rfl⟩ := b.only_order second other a loss
    exact ⟨rfl,rfl⟩
  subst y
  cases t with
  | zero => omega
  | succ i =>
    have prior : Reached w (i+1) (pos w blank i) := ⟨i,by omega,rfl⟩
    have diff : pos w blank i ≠ pos w blank (i+1) := by
      rw [next_pos]
      cases dir w blank (i+1) <;> simp [neighbour,Prod.ext_iff] <;> omega
    have p : ¬ Beyond sx sy (pos w blank (i+1)) (pos w blank i) := fun d => diff (a.2 _ prior d)
    have q : ¬ Beyond u v (pos w blank (i+1)) (pos w blank i) := fun d => diff (b.2 _ prior d)
    have left := (a.loss_iff.mp loss).1
    have right := (b.loss_iff.mp other).1
    rw [next_pos w blank (i+1),next_dir w blank (i+1),next_pos w blank i] at left right
    rw [next_pos] at p q
    exact turns _ _ left right p q

private def sideOrders : Side → (Bool × Bool) × (Bool × Bool)
  | .north => ((false,true),(true,true))
  | .east => ((true,false),(true,true))
  | .south => ((false,false),(true,false))
  | .west => ((false,false),(false,true))

private theorem forward {p : Cell} {d : Side} (h : Beyond sx sy p (neighbour p d)) :
    (sx,sy) = (sideOrders d).1 ∨ (sx,sy) = (sideOrders d).2 := by
  cases d <;> cases sx <;> cases sy <;>
    simp [Beyond,orient,neighbour,sideOrders] at h ⊢ <;> omega

/-- Count losses as pairs (corner order, site). If a remote loss occurs,
only one order can lose anything. Otherwise only the departure can be
lost, in at most the two orders facing the direction of the step. -/
theorem two_losses (w : Word) (t : Nat) :
    ∃ a b : (Bool × Bool) × Cell, ∀ sx sy z,
      Extreme sx sy (Reached w t) z → ¬ Extreme sx sy (Reached w (t+1)) z →
      ((sx,sy),z) = a ∨ ((sx,sy),z) = b := by
  by_cases remote : ∃ u v y, Extreme u v (Reached w t) y ∧ pos w blank t ≠ y ∧
      ¬ Extreme u v (Reached w (t+1)) y
  · obtain ⟨u,v,y,e,off,loss⟩ := remote
    refine ⟨((u,v),y),((u,v),pos w blank t),?_⟩
    intro sx sy z a gone
    obtain ⟨rfl,rfl⟩ := e.only_order off loss a gone
    by_cases hit : pos w blank t = z
    · exact Or.inr (by rw [hit])
    · exact Or.inl (by rw [e.unique_remote a off hit loss gone])
  · let orders := sideOrders (dir w blank (t+1))
    refine ⟨(orders.1,pos w blank t),(orders.2,pos w blank t),?_⟩
    intro sx sy z a gone
    have hit : pos w blank t = z :=
      Classical.byContradiction fun h => remote ⟨sx,sy,z,a,h,gone⟩
    subst z
    have step := (a.loss_iff.mp gone).1
    rw [next_pos] at step
    exact (forward step).imp (fun h => by rw [h]) (fun h => by rw [h])

end TurmiteInterop.Itinerary.Corner
