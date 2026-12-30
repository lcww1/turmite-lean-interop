import LastFailure.Complexity

/-! An exact count of missing box changes. Sliding a period window removes
one departure and adds one. Both can change an edge on the same step. -/
namespace AtlasFrontier.LastFailure.Edges
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxHeartbeats 4000000
attribute [local irreducible] orbit

private def directed (d x : Int) := if d < 0 then -x else if 0 < d then x else 0
private def score (d : Cell) (U : Panel) :=
  directed d.1 U.west + directed d.1 (U.west+U.width) +
  directed d.2 U.south + directed d.2 (U.south+U.height)

variable {w : Word} {T p : Nat} {d x y : Cell} {U V W : Panel}

private theorem neg (d : Cell) (U : Panel) : score (-d.1,-d.2) U = -score d U := by
  simp only [score,directed]
  omega

private theorem ends (h : U.Inside x) :
    U.Inside (U.west,U.south) ∧ U.Inside (U.west+U.width-1,U.south+U.height-1) := by
  simp only [Panel.Inside] at *
  omega

theorem panel_equal (h : U.Inside x) (i : ∀ z, U.Inside z → V.Inside z)
    (j : ∀ z, V.Inside z → U.Inside z) : U = V := by
  have a := i _ (ends h).1
  have b := i _ (ends h).2
  have c := j _ (ends a).1
  have e := j _ (ends a).2
  cases U; cases V
  simp only [Panel.Inside] at *
  congr <;> omega

private def enlarged (U : Panel) (y z : Cell) :=
  min U.west y.1 ≤ z.1 ∧ z.1 < max (U.west+U.width) (y.1+1) ∧
  min U.south y.2 ≤ z.2 ∧ z.2 < max (U.south+U.height) (y.2+1)

private theorem closed (U : Panel) (y : Cell) : BoxClosed (enlarged U y) := by
  intro a b c e z ha hb hc he hz
  simp only [enlarged,Between] at *
  omega

private theorem coordinate {l r l' r' a b v : Int}
    (al : l ≤ a) (ar : a < r) (eq : b = a+v)
    (lo : l' = min l b) (hi : r' = max r (b+1)) (near : l-1 ≤ b ∧ b ≤ r) :
    directed v l' + directed v r' - (directed v l + directed v r) =
      if l ≤ b ∧ b < r then 0 else 1 := by
  simp only [directed]
  omega

private theorem tip (start : U.Inside x) (eq : y = shift d 1 x)
    (adj : ∃ z h, U.Inside z ∧ neighbour z h = y)
    (part : ∀ z, U.Inside z → W.Inside z) (last : W.Inside y)
    (tight : ∀ R, BoxClosed R → (∀ z, U.Inside z → R z) → R y → ∀ z, W.Inside z → R z) :
    (U.Inside y → U = W) ∧
    score d W - score d U = if U.Inside y then 0 else 1 := by
  refine ⟨fun e => panel_equal start part (tight _ (panel_closed U) (fun _ h => h) e),?_⟩
  have sub : ∀ z, W.Inside z → enlarged U y z :=
    tight _ (closed U y) (by intro z h; simp only [enlarged,Panel.Inside] at *; omega)
      (by simp only [enlarged]; omega)
  have a := part _ (ends start).1
  have b := part _ (ends start).2
  have c := sub _ (ends last).1
  have e := sub _ (ends last).2
  simp only [Panel.Inside,enlarged] at a b c e last start
  have xlo : W.west = min U.west y.1 := by omega
  have xhi : W.west+W.width = max (U.west+U.width) (y.1+1) := by omega
  have ylo : W.south = min U.south y.2 := by omega
  have yhi : W.south+W.height = max (U.south+U.height) (y.2+1) := by omega
  clear a b c e part last tight sub
  simp only [shift,Int.natCast_one,Int.one_mul,Prod.ext_iff] at eq
  obtain ⟨z,h,inside,rfl⟩ := adj
  have near : U.west-1 ≤ (neighbour z h).1 ∧ (neighbour z h).1 ≤ U.west+U.width ∧
      U.south-1 ≤ (neighbour z h).2 ∧ (neighbour z h).2 ≤ U.south+U.height := by
    cases h <;> simp only [neighbour,Panel.Inside] at inside ⊢ <;> omega
  have hx := coordinate start.1 start.2.1 eq.1 xlo xhi ⟨near.1,near.2.1⟩
  have hy := coordinate start.2.2.1 start.2.2.2 eq.2 ylo yhi near.2.2
  have one : (U.west ≤ (neighbour z h).1 ∧ (neighbour z h).1 < U.west+U.width) ∨
      (U.south ≤ (neighbour z h).2 ∧ (neighbour z h).2 < U.south+U.height) := by
    cases h <;> simp only [neighbour,Panel.Inside] at inside ⊢ <;> omega
  clear eq xlo xhi ylo yhi near
  simp only [score,Panel.Inside]
  omega


/-- One shift loses a necessary cell and gains a different necessary cell. -/
def joint (w : Word) (p t : Nat) (U V : Panel) : Nat :=
  if ¬ V.Inside (orbit w t).cell ∧ ¬ U.Inside (orbit w (t+p)).cell then 1 else 0

def doubles (w : Word) (T p : Nat) (f : Nat → Panel) : Nat → Nat
  | 0 => 0
  | n+1 => doubles w T p f n + joint w p (T+n) (f n) (f (n+1))

private theorem advance (w : Word) (t : Nat) :
    neighbour (orbit w t).cell (orbit w (t+1)).heading = (orbit w (t+1)).cell := by
  simp [orbit,step]

private theorem withdraw (w : Word) (t : Nat) :
    neighbour (orbit w (t+1)).cell (orbit w (t+1)).heading.opposite = (orbit w t).cell := by
  rw [← advance w t]
  cases (orbit w (t+1)).heading <;> simp [Side.opposite,neighbour]

/-- A unit step can change at most one side by dropping the first
departure, and at most one side by appending the last one. -/
private theorem slide (hp : 0 < p)
    (tr : (orbit w (T+p)).cell = shift d 1 (orbit w T).cell)
    (u : Hull w T p U) (v : Hull w (T+1) p V) :
    score d V - score d U = (changed U V : Int) + joint w p T U V := by
  obtain ⟨W,m⟩ := hull_exists w T (by omega : 0 < p+1)
  have x : U.Inside (orbit w T).cell := u.cover 0 hp
  have y : V.Inside (orbit w (T+p)).cell := by
    simpa only [show T+1+(p-1)=T+p by omega] using v.cover (p-1) (by omega)
  have left : ∀ z, U.Inside z → W.Inside z :=
    u.minimal _ (panel_closed _) fun i hi => m.cover i (by omega)
  have right : ∀ z, V.Inside z → W.Inside z := by
    apply v.minimal _ (panel_closed _)
    intro i hi
    rw [Nat.add_assoc]
    exact m.cover _ (by omega)
  have adj : ∃ z h, U.Inside z ∧ neighbour z h = (orbit w (T+p)).cell := by
    refine ⟨_,(orbit w (T+(p-1)+1)).heading,u.cover (p-1) (by omega),?_⟩
    rw [show T+p=T+(p-1)+1 by omega]
    exact advance w _
  have back : ∃ z h, V.Inside z ∧ neighbour z h = (orbit w T).cell :=
    ⟨_,_,v.cover 0 hp,withdraw w T⟩
  have f := tip x tr adj left (right _ y) (by
    intro R c h k
    apply m.minimal _ c
    intro i hi
    rcases Nat.eq_or_lt_of_le (show i ≤ p by omega) with rfl|lt
    · exact k
    exact h _ (u.cover i lt))
  have eq : (orbit w T).cell = shift (-d.1,-d.2) 1 (orbit w (T+p)).cell := by
    rw [tr]; exact Prod.ext (by simp [shift];omega) (by simp [shift];omega)
  have g := tip y eq back right (left _ x) (by
    intro R c h k
    apply m.minimal _ c
    rintro (_|i) hi
    · exact k
    rw [show T+i.succ=T+1+i by omega]
    exact h _ (v.cover i (by omega)))
  rw [neg,neg] at g
  by_cases e : U = V
  · subst V
    simp [changed,joint,x,y]
  have change : changed U V = 1 := by
    unfold changed
    split
    · next same =>
      apply False.elim; apply e; cases U; cases V; simp only at same; congr <;> omega
    · rfl
  have one : ¬ (U.Inside (orbit w (T+p)).cell ∧ V.Inside (orbit w T).cell) :=
    fun ⟨a,b⟩ => e ((f.1 a).trans (g.1 b).symm)
  rw [change,joint]
  have fa := f.2
  have gb := g.2
  by_cases a : U.Inside (orbit w (T+p)).cell <;> by_cases b : V.Inside (orbit w T).cell <;>
    simp only [a,b,not_true_eq_false,not_false_eq_true,false_and,true_and,ite_true,ite_false] at fa gb one ⊢ <;> omega


def moved (d : Cell) (U : Panel) : Panel := ⟨U.west+d.1,U.south+d.2,U.width,U.height⟩

theorem periodic (hp : 0 < p) (tr : Translation.Positions w d p T)
    (u : Hull w T p U) (v : Hull w (T+p) p V) : V = moved d U := by
  have loc (i : Nat) : (orbit w (T+p+i)).cell = shift d 1 (orbit w (T+i)).cell := by
    rw [Nat.add_right_comm]
    exact tr _ (by omega)
  refine panel_equal (v.cover 0 hp) ?_ ?_
  · apply v.minimal _ (panel_closed _)
    intro i hi
    rw [loc]
    have h := u.cover i hi
    simp only [moved,Panel.Inside,shift,Int.natCast_one,Int.one_mul] at h ⊢
    omega
  have lift : ∀ z, U.Inside z → V.Inside (shift d 1 z) := by
    apply u.minimal (fun z => V.Inside (shift d 1 z))
    · intro a b c e z ha hb hc he hz
      simp only [Panel.Inside,shift,Between] at *
      omega
    intro i hi
    rw [← loc]
    exact v.cover i hi
  intro z hz
  have h := lift (z.1-d.1,z.2-d.2) (by
    simp only [moved,Panel.Inside] at hz ⊢
    omega)
  simpa [shift] using h

private theorem variation (hp : 0 < p) (tr : Translation.Positions w d p T)
    (f : Nat → Panel) (h : ∀ i, i ≤ p → Hull w (T+i) p (f i))
    (n : Nat) (hn : n ≤ p) :
    score d (f n) - score d (f 0) =
      (changes f n : Int) + doubles w T p f n := by
  induction n with
  | zero => simp [changes,doubles]
  | succ n ih =>
    have v := h (n+1) hn
    rw [← Nat.add_assoc] at v
    have a := slide (T := T+n) (d := d) hp (tr _ (by omega)) (h n (by omega)) v
    have b := ih (by omega)
    rw [changes,doubles]
    omega

/-- The ordinary upper bound minus the run count equals one for a change
across the wrap, plus one for every simultaneous loss and gain, including
any such event on the wrap. Only position translation is needed. -/
theorem accounting (hp : 0 < p) (tr : Translation.Positions w d p T)
    (f : Nat → Panel) (h : ∀ i, i ≤ p → Hull w (T+i) p (f i)) :
    1 + changes f (p-1) + changed (f (p-1)) (f p) + doubles w T p f p =
      1 + 2*(d.1.natAbs+d.2.natAbs) := by
  have eq := periodic hp tr (h 0 (Nat.zero_le _)) (h p (Nat.le_refl _))
  have total : score d (f p) - score d (f 0) = 2*((d.1.natAbs : Int)+d.2.natAbs) := by
    rw [eq]
    simp only [score,moved,directed]
    omega
  have sum := variation hp tr f h p (Nat.le_refl _)
  have last : changes f p = changes f (p-1) + changed (f (p-1)) (f p) := by
    cases p
    · omega
    · rfl
  omega

end AtlasFrontier.LastFailure.Edges
