import Short62.Predecessor

/-! When the rectangular test is already successful at the first
observation clock, the previous departure must be outside the panel. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit
variable {w : Word} {p t : Nat} {d : Cell} {U : Panel}

/-- The signed component of the drift along the incoming heading. -/
def along (d : Cell) : Side → Int
  | .north => d.2
  | .east => d.1
  | .south => -d.2
  | .west => -d.1

private theorem edge {z : Cell} (h : Side)
    (out : ¬ U.Inside z) (land : U.Inside (neighbour z h)) (late : U.Inside (shift d 1 z)) :
    0 < along d h := by
  cases h <;> simp [along,Panel.Inside,neighbour,shift] at * <;> omega

theorem outside (r : Rectangle w (t+1) p d U) (first : ¬ Translation.Events w d p t) :
    ¬ U.Inside (orbit w t).cell :=
  r.excludes_conflict r.readings (predecessor_conflict r.readings first)
    (Nat.le_refl _) _ 0 (by simp)

/-- An immediate rectangle forces strictly forward motion. Its first
and last departures are the successor and translate of the omitted cell. -/
theorem forward (r : Rectangle w (t+1) p d U) (first : ¬ Translation.Events w d p t) :
    0 < along d (orbit w (t+1)).heading := by
  have hp := r.positive
  refine edge _ (outside r first) ?_ ?_
  · have h := r.inside 0 hp
    simpa only [Nat.add_zero,orbit,step] using h
  rw [← predecessor_position r.readings]
  exact r.contains_time (by omega) (by omega)

private theorem agree_count {f g : Nat → Panel} {n : Nat} (eq : ∀ i, i ≤ n → f i = g i) :
    changes f n = changes g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [changes,changes,ih (fun i hi => eq i (by omega)),eq n (by omega),eq _ (Nat.le_refl _)]

private theorem retreat (U : Panel) (d : Cell) :
    BoxClosed (fun z => U.Inside (back d 1 z)) := by
  intro a b c e z ha hb hc he h
  simp only [Panel.Inside,back,Between] at *
  omega

/-- An omitted predecessor consumes one unit of edge variation at
the wrap. The box may still fail for another reason. -/
theorem exterior_bound (hp : 0 < p) (tr : Translation.Events w d p (t+1))
    (cover : ∀ i, i < p → U.Inside (orbit w (t+1+i)).cell)
    (off : ¬ U.Inside (orbit w t).cell)
    (f : Nat → Panel) (h : ∀ i, i < p → Hull w (t+1+i) p (f i)) :
    1 + changes f (p-1) ≤ 2*(d.1.natAbs + d.2.natAbs) := by
  obtain ⟨V,v⟩ := hull_exists w (t+1+p) hp
  have sub : ∀ x, V.Inside x → U.Inside (back d 1 x) := by
    apply v.minimal _ (retreat U d)
    intro i hi
    rw [Nat.add_right_comm]
    have e : (orbit w (t+1+i+p)).cell = shift d 1 (orbit w (t+1+i)).cell :=
      congrArg Reading.cell (tr _ (by omega))
    rw [e,back_shift]
    exact cover i hi
  have ne : f (p-1) ≠ V := by
    intro eq
    have hit := (h (p-1) (by omega)).cover 0 hp
    rw [eq,show t+1+(p-1)+0=t+p by omega,predecessor_position tr] at hit
    have bad := sub _ hit
    rw [back_shift] at bad
    exact off bad
  let g (i : Nat) := if i = p then V else f i
  have same (i) (hi : i ≤ p-1) : g i = f i := ite_eq_right (by omega)
  have upper : changes g p ≤ 2*(d.1.natAbs+d.2.natAbs) := by
    apply profile_steps tr hp g (Nat.le_refl p)
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · simpa only [g,ite_true] using v
    rw [same i (by omega)]
    exact h i lt
  have cost : changed (f (p-1)) V = 1 := by
    unfold changed
    split
    · rename_i eq
      apply False.elim
      apply ne
      generalize f (p-1) = X at *
      cases X; cases V
      simp only at eq; obtain ⟨rfl,rfl,rfl,rfl⟩ := eq; rfl
    rfl
  have last : changes g p = changes f (p-1) + 1 := by
    conv => lhs; arg 2; rw [show p=p-1+1 by omega]
    rw [changes,agree_count same,same _ (Nat.le_refl _),show p-1+1=p by omega]
    change changes f (p-1) + changed (f (p-1)) (if p=p then V else f p) = _
    rw [ite_eq_left rfl,cost]
  omega

/-- One unit of the total edge variation is spent on the transition
across the period boundary. Thus no immediate rectangle at the first
positive full-observation clock attains the ordinary linear run bound. -/
theorem immediate_bound (r : Rectangle w (t+1) p d U)
    (first : ¬ Translation.Events w d p t)
    (f : Nat → Panel) (h : ∀ i, i < p → Hull w (t+1+i) p (f i)) :
    1 + changes f (p-1) ≤ 2*(d.1.natAbs + d.2.natAbs) :=
  exterior_bound r.positive r.readings r.inside (outside r first) f h

end AtlasFrontier.LastFailure
