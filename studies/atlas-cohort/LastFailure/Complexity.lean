import LastFailure.Schedule

/-! Only a bounded number of different departure boxes occur within
one period. The bound depends on displacement, even at a very long lag. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
variable {w : Word} {T S p : Nat} {d : Cell} {U V : Panel}

private def margin (W : Panel) (d : Cell) (z : Cell) : Prop :=
  W.west + min 0 d.1 ≤ z.1 ∧ z.1 < W.west + W.width + max 0 d.1 ∧
  W.south + min 0 d.2 ≤ z.2 ∧ z.2 < W.south + W.height + max 0 d.2

private theorem closed (W : Panel) (d : Cell) : BoxClosed (margin W d) := by
  intro a b c e z ha hb hc he hz
  unfold Between at hz
  unfold margin at *
  omega

private theorem extend_box (W : Panel) (d : Cell) (z : Cell)
    (h : W.Inside z) : margin W d z ∧ margin W d (shift d 1 z) := by
  simp [Panel.Inside,margin,shift] at *
  omega

/-- Every later departure is either shared or is the translate of an
earlier one. Both inclusions matter to control both extrema. -/
private theorem sandwich (tr : Translation.Events w d p T)
    (u : Hull w S p U) {i : Nat} (v : Hull w (S+i) p V)
    (lo : T ≤ S) (hi : i ≤ p) :
    (∀ z, V.Inside z → margin U d z) ∧
    (∀ z, U.Inside z → margin V (-d.1,-d.2) z) := by
  constructor
  · apply v.minimal _ (closed U d)
    intro j hj
    by_cases h : i+j < p
    · rw [Nat.add_assoc]
      exact (extend_box U d _ (u.cover (i+j) h)).1
    · rw [show S+i+j=S+(i+j-p)+p by omega]
      have eq : (orbit w (S+(i+j-p)+p)).cell = shift d 1 (orbit w (S+(i+j-p))).cell :=
        congrArg Reading.cell (tr _ (by omega))
      rw [eq]
      exact (extend_box U d _ (u.cover _ (by omega))).2
  apply u.minimal _ (closed V _)
  intro j hj
  by_cases h : i ≤ j
  · rw [show S+j=S+i+(j-i) by omega]
    exact (extend_box V _ _ (v.cover _ (by omega))).1
  · have eq : (orbit w (S+j+p)).cell = shift d 1 (orbit w (S+j)).cell :=
      congrArg Reading.cell (tr _ (by omega))
    have a := v.cover (j+p-i) (by omega)
    rw [show S+i+(j+p-i)=S+j+p by omega,eq] at a
    have b := (extend_box V (-d.1,-d.2) _ a).2
    simp only [margin,shift] at b ⊢; omega

private def oriented (u x : Int) := if u < 0 then -x else x

private theorem change {u x y : Int} (lo : x+min 0 u ≤ y) (hi : y ≤ x+max 0 u) :
    let diff := oriented u y - oriented u x
    0 ≤ diff ∧ diff ≤ u.natAbs ∧ (diff = 0 → x = y) := by
  simp only [oriented]
  split <;> omega

private def score (d : Cell) (W : Panel) :=
  oriented d.1 W.west + oriented d.1 (W.west+W.width) +
  oriented d.2 W.south + oriented d.2 (W.south+W.height)

private theorem corners (hp : 0 < p) (u : Hull w S p U) :
    U.Inside (U.west,U.south) ∧
    U.Inside (U.west+U.width-1,U.south+U.height-1) := by
  have h := u.cover 0 hp
  simp only [Panel.Inside] at *
  omega

private theorem variation (tr : Translation.Events w d p T) (hp : 0 < p)
    (u : Hull w S p U) {i : Nat} (v : Hull w (S+i) p V)
    (lo : T ≤ S) (hi : i ≤ p) :
    0 ≤ score d V - score d U ∧
    score d V - score d U ≤ 2*((d.1.natAbs:Int) + d.2.natAbs) ∧
    (score d V = score d U → U = V) := by
  obtain ⟨a,b⟩ := sandwich tr u v lo hi
  have c := a _ (corners hp v).1
  have e := a _ (corners hp v).2
  have f := b _ (corners hp u).1
  have g := b _ (corners hp u).2
  simp only [margin] at c e f g
  have left := change c.1 (by omega)
  have bottom := change c.2.2.1 (by omega)
  have right := change (u := d.1) (x := U.west + U.width) (y := V.west + V.width)
    (by omega) (by omega)
  have top := change (u := d.2) (x := U.south + U.height) (y := V.south + V.height)
    (by omega) (by omega)
  clear c e f g
  unfold score
  refine ⟨by omega,by omega,?_⟩
  intro eq
  cases U
  cases V
  simp only at *
  congr <;> omega

def changed (U V : Panel) : Nat :=
  if U.west = V.west ∧ U.south = V.south ∧ U.width = V.width ∧ U.height = V.height
  then 0 else 1

def changes (boxAt : Nat → Panel) : Nat → Nat
  | 0 => 0
  | n+1 => changes boxAt n + changed (boxAt n) (boxAt (n+1))

/-- Count changes up to and including the transition between periods.
At m = p this compares the last hull with the translate of the first. -/
theorem profile_steps (tr : Translation.Events w d p T) (hp : 0 < p)
    (boxAt : Nat → Panel) {m : Nat} (le : m ≤ p)
    (h : ∀ i, i ≤ m → Hull w (T+i) p (boxAt i)) :
    changes boxAt m ≤ 2*(d.1.natAbs + d.2.natAbs) := by
  have count (n : Nat) (hn : n ≤ m) :
      (changes boxAt n : Int) ≤ score d (boxAt n) - score d (boxAt 0) := by
    induction n with
    | zero => simp [changes]
    | succ n ih =>
      have v := h (n+1) hn
      rw [← Nat.add_assoc] at v
      obtain ⟨pos,_,same⟩ := variation tr hp (h n (by omega)) v (by omega) (by omega)
      have := ih (by omega)
      rw [changes,Int.natCast_add,changed]
      split
      · omega
      next ne =>
        have strict : score d (boxAt (n+1)) ≠ score d (boxAt n) :=
          fun e => ne (by rw [same e]; simp)
        omega
  have u := h 0 (Nat.zero_le m)
  rw [Nat.add_zero] at u
  have upper := (variation tr hp u (h m (by omega)) (by omega) (by omega)).2.1
  have := count m (by omega)
  omega

/-- Compress the p starts into maximal runs of identical hulls. There
are at most 1 + 2 (|dx| + |dy|) runs, independently of the lag. -/
theorem profile_bound (tr : Translation.Events w d p T) (hp : 0 < p)
    (boxAt : Nat → Panel) (h : ∀ i, i < p → Hull w (T+i) p (boxAt i)) :
    1 + changes boxAt (p-1) ≤ 1 + 2*(d.1.natAbs + d.2.natAbs) :=
  Nat.add_le_add_left (profile_steps tr hp boxAt (by omega : p-1 ≤ p)
    (fun i hi => h i (by omega))) 1

end AtlasFrontier.LastFailure
