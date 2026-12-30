import Short38.Balance

/-! The final slide of a period window. On the exact observation clock
an entering point can change an edge even when the predecessor lies in
the first panel. A simultaneous loss accounts for one further missing run. -/
namespace AtlasFrontier.WrapCases
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure LastFailure.Edges Rectangle Short62
set_option autoImplicit false
attribute [local irreducible] orbit

def Windows (w : Word) (T p : Nat) (f : Nat → Panel) :=
  ∀ i, i ≤ p → Hull w (T+i) p (f i)

/-- Both cases require a gain on the last slide. The flag records whether
the outgoing point is also lost. The number of interior double events is
zero, so this slide alone accounts for the entire deficit. -/
structure Crossing (w : Word) (T p runs : Nat) (loss : Bool) : Prop where
  exists_windows : ∃ f, Windows w T p f
  all : ∀ f, Windows w T p f →
    decide ((f 0).Inside (orbit w (T-1)).cell) = !loss ∧
    ¬ (f (p-1)).Inside (orbit w (T+(p-1)+p)).cell ∧
    changed (f (p-1)) (f p) = 1 ∧
    joint w p (T+(p-1)) (f (p-1)) (f p) = (if loss then 1 else 0) ∧
    1 + changes f (p-1) = runs ∧ doubles w T p f (p-1) = 0

theorem crossing {w : Word} {T p runs : Nat} {d : Cell} {loss : Bool} {xs : List Cell}
    (ht : 0 < T) (hp : 0 < p)
    (ev : Translation.Events w d p T) (walk : Path w T p xs)
    (B : Panel) (plan : List Profile)
    (fits : (plan.all fun g => g.check B p (xs ++ xs.map (shift d 1))) = true)
    (find : ((List.range p).all fun i =>
        (plan.find? (fun g => decide (g.lo ≤ i ∧ i < g.stop))).isSome) = true)
    (count : 1 + changes (panelAt B plan) (p-1) = runs)
    (endpt : p-1 < xs.length)
    (out : decide ((Edges.moved d (panelAt B plan 0)).Inside xs[p-1]) = !loss)
    (gain : ¬ (panelAt B plan (p-1)).Inside (shift d 1 xs[p-1]))
    (total : runs + 1 + (if loss then 1 else 0) = 1 + 2*(d.1.natAbs+d.2.natAbs)) :
    Crossing w T p runs loss := by
  have pos : Translation.Positions w d p T := fun t h => congrArg Reading.cell (ev t h)
  constructor
  · let h (i : Nat) := hull_exists w (T+i) hp
    exact ⟨fun i => Classical.choose (h i),fun i _ => Classical.choose_spec (h i)⟩
  intro f h
  have eq (i : Nat) (hi : i < p) : f i = panelAt B plan i := by
    apply Short38.same hp (h i (Nat.le_of_lt hi))
    obtain ⟨g,e⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp find i (List.mem_range.mpr hi))
    have m := List.mem_of_find?_eq_some e
    have valid := List.find?_some e
    obtain ⟨lo,up⟩ := of_decide_eq_true valid
    unfold panelAt
    rw [e]
    exact ((Profile.sound (walk.twice ev) (List.all_eq_true.mp fits g m)).2.2 i lo up).1
  have num (i : Nat) (hi : i < p) : changes f i = changes (panelAt B plan) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [changes,changes,ih (by omega),eq _ hi,eq i (by omega)]
  have runsEq : 1 + changes f (p-1) = runs := by rw [num _ (by omega),count]
  have last := periodic hp pos (h 0 (Nat.zero_le _)) (h p (Nat.le_refl _))
  rw [← eq 0 hp,← last,walk.2 _ endpt] at out
  rw [← eq _ (by omega),walk.2 _ endpt,← pos _ (by omega)] at gain
  have pre : (orbit w (T+(p-1))).cell = shift d 1 (orbit w (T-1)).cell := by
    rw [show T+(p-1)=T-1+p by omega]
    apply predecessor_position
    rw [show T-1+1=T by omega]; exact ev
  have aligned : (f p).Inside (orbit w (T+(p-1))).cell ↔
      (f 0).Inside (orbit w (T-1)).cell := by
    rw [last,pre]
    simp only [Panel.Inside,Edges.moved,shift,Int.natCast_one,Int.one_mul]
    omega
  have pred : decide ((f 0).Inside (orbit w (T-1)).cell) = !loss := by
    rw [← out,decide_eq_decide]; exact aligned.symm
  have diff : changed (f (p-1)) (f p) = 1 := by
    have cell := (h p (Nat.le_refl _)).cover (p-1) (by omega)
    rw [Nat.add_right_comm] at cell
    unfold changed
    split
    · next e =>
      simp only [Panel.Inside] at cell gain
      omega
    · rfl
  have both : joint w p (T+(p-1)) (f (p-1)) (f p) = (if loss then 1 else 0) := by
    cases loss <;> simp at out <;> simp [joint,out,gain]
  have balance := accounting hp pos f h
  have stop : p-1+1 = p := by omega
  have recEq := congrArg (doubles w T p f) stop
  rw [doubles,stop,both] at recEq
  exact ⟨pred,gain,diff,both,runsEq,by omega⟩

/-- The same test directly on the windows that straddle the clock.
The predecessor position necessarily translates one step earlier than
the observed symbols. No earlier symbol match is required. -/
theorem Crossing.boundary {w : Word} {T p runs : Nat} {d : Cell} {loss : Bool}
    (e : Crossing w T p runs loss) (ht : 0 < T) (hp : 0 < p)
    (ev : Translation.Events w d p T) {U V : Panel}
    (before : Hull w (T-1) p U) (after : Hull w T p V) :
    decide (V.Inside (orbit w (T-1)).cell) = !loss ∧
    ¬ U.Inside (orbit w (T-1+p)).cell ∧ U ≠ V := by
  obtain ⟨f,h⟩ := e.exists_windows
  obtain ⟨pred,gain,_⟩ := e.all f h
  rw [Short38.same hp (h 0 (Nat.zero_le _)) after] at pred
  have early : Translation.Positions w d p (T-1) := by
    intro t lt
    by_cases ok : T ≤ t
    · exact congrArg Reading.cell (ev _ ok)
    · have eq : t+1 = T := by omega
      exact predecessor_position (by rw [eq]; exact ev)
  have prev : Hull w (T-1+p) p (f (p-1)) := by
    rw [show T-1+p = T+(p-1) by omega]; exact h _ (by omega)
  rw [periodic hp early before prev,
      show T+(p-1)+p = T-1+p+p by omega,early _ (by omega)] at gain
  have outside : ¬ U.Inside (orbit w (T-1+p)).cell := by
    simp only [Panel.Inside,Edges.moved,shift,Int.natCast_one,Int.one_mul] at gain ⊢
    omega
  refine ⟨pred,outside,?_⟩
  rintro rfl
  apply outside
  rw [show T-1+p = T+(p-1) by omega]
  exact after.cover _ (by omega)

end AtlasFrontier.WrapCases
