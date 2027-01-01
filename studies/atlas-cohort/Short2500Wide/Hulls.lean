import Short350.Pieces

/-! Exact block hulls with empty intervals allowed. For every run of starts
we will compare the hull of the common block to that of the union block.
Both are obtained by adjoining a suffix to a translated prefix. -/
namespace AtlasFrontier.Short2500Wide.Hulls
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle Short350.Intervals
set_option autoImplicit false
attribute [local irreducible] orbit

def empty : Panel := ⟨0,0,0,0⟩

def unite (A B : Panel) :=
  if A.width = 0 ∨ A.height = 0 then B
  else if B.width = 0 ∨ B.height = 0 then A
  else
    let x := min A.west B.west
    let y := min A.south B.south
    ⟨x,y,(max (A.west+A.width) (B.west+B.width)-x).toNat,
      (max (A.south+A.height) (B.south+B.height)-y).toNat⟩

def move (d : Cell) (A : Panel) : Panel :=
  ⟨A.west+d.1,A.south+d.2,A.width,A.height⟩

variable {w : Word} {A B : Panel} {d : Cell} {T i j k p : Nat}

theorem subsumes {z : Cell} (h : A.Inside z ∨ B.Inside z) : (unite A B).Inside z := by
  unfold unite
  split
  · simp only [Panel.Inside] at *
    omega
  split <;> simp only [Panel.Inside] at * <;> omega

private theorem corners (U : Panel) {R : Cell → Prop}
    (all : ∀ z, U.Inside z → R z) (full : ¬ (U.width=0 ∨ U.height=0)) :
    R (U.west,U.south) ∧ R (U.west+U.width-1,U.south+U.height-1) := by
  constructor <;> apply all <;> simp only [Panel.Inside] <;> omega

theorem encloses {R : Cell → Prop} (closed : BoxClosed R)
    (a : ∀ z, A.Inside z → R z) (b : ∀ z, B.Inside z → R z) :
    ∀ z, (unite A B).Inside z → R z := by
  unfold unite
  split
  · exact b
  rename_i ha
  split
  · exact a
  rename_i hb
  obtain ⟨la,ua⟩ := corners A a ha
  obtain ⟨lb,ub⟩ := corners B b hb
  intro z hz
  have west : ∃ x, R x ∧ x.1 = min A.west B.west := by
    by_cases e : A.west ≤ B.west
    · exact ⟨_,la,by simp;omega⟩
    exact ⟨_,lb,by simp;omega⟩
  have east : ∃ x, R x ∧ x.1 = max (A.west+A.width) (B.west+B.width)-1 := by
    by_cases e : A.west+A.width ≤ B.west+B.width
    · exact ⟨_,ub,by simp;omega⟩
    exact ⟨_,ua,by simp;omega⟩
  have south : ∃ x, R x ∧ x.2 = min A.south B.south := by
    by_cases e : A.south ≤ B.south
    · exact ⟨_,la,by simp;omega⟩
    exact ⟨_,lb,by simp;omega⟩
  have north : ∃ x, R x ∧ x.2 = max (A.south+A.height) (B.south+B.height)-1 := by
    by_cases e : A.south+A.height ≤ B.south+B.height
    · exact ⟨_,ub,by simp;omega⟩
    exact ⟨_,ua,by simp;omega⟩
  obtain ⟨l,hl,el⟩ := west
  obtain ⟨r,hr,er⟩ := east
  obtain ⟨s,hs,es⟩ := south
  obtain ⟨n,hn,en⟩ := north
  apply closed l r s n z hl hr hs hn
  simp only [Panel.Inside,Between] at *
  omega

/-- Half-open interval in coordinates relative to T. -/
def Span (w : Word) (T i j : Nat) (A : Panel) :=
  i ≤ j ∧ Hull w (T+i) (j-i) A

theorem zero : Span w T i i empty := by
  refine ⟨Nat.le_refl _,⟨by intro n h;omega,?_⟩⟩
  intro _ _ _ z hz
  simp only [Panel.Inside,empty] at hz
  omega

theorem Span.append (u : Span w T i j A) (v : Span w T j k B) :
    Span w T i k (unite A B) := by
  obtain ⟨lo,a⟩ := u
  obtain ⟨hi,b⟩ := v
  refine ⟨by omega,⟨?_,?_⟩⟩
  · intro n hn
    apply subsumes
    by_cases left : n < j-i
    · exact Or.inl (a.cover n left)
    rw [show T+i+n=T+j+(i+n-j) by omega]
    exact Or.inr (b.cover _ (by omega))
  intro R closed hits
  apply encloses closed
  · exact a.minimal R closed (fun n hn => hits _ (by omega))
  apply b.minimal R closed
  intro n hn
  rw [show T+j+n=T+i+(j+n-i) by omega]
  exact hits _ (by omega)

theorem Span.shifted (u : Span w T i j A) (ev : Translation.Events w d p T) :
    Span w T (p+i) (p+j) (move d A) := by
  obtain ⟨lo,a⟩ := u
  have step (n : Nat) : (orbit w (T+(p+i)+n)).cell = shift d 1 (orbit w (T+i+n)).cell := by
    rw [show T+(p+i)+n = T+i+n+p by omega]
    exact congrArg Reading.cell (ev _ (by omega))
  unfold Span
  rw [show p+j-(p+i) = j-i by omega]
  refine ⟨by omega,⟨?_,?_⟩⟩
  · intro n hn
    rw [step]
    have := a.cover n hn
    simp only [Panel.Inside,move,shift,Int.natCast_one,Int.one_mul] at *
    omega
  intro R closed hits z hz
  have stable : BoxClosed (fun x => R (shift d 1 x)) := by
    intro _ _ _ _ _ ha hb hc he hx
    apply closed _ _ _ _ _ ha hb hc he
    simp only [Between,shift] at *
    omega
  have pre : A.Inside (back d 1 z) := by
    simp only [Panel.Inside,move,back,Int.natCast_one,Int.one_mul] at *
    omega
  have h := a.minimal _ stable (fun n hn => by rw [← step]; exact hits n hn) _ pre
  simpa only [shift_back] using h

def union : List Profile → Panel
  | [] => empty
  | r::rs => unite r.box (union rs)

theorem contiguous {rs : List Profile} (chainOk : chain j i rs = true) (tight : Tight w T rs) :
    Span w T i j (union rs) := by
  induction rs generalizing i with
  | nil =>
    simp [chain] at chainOk
    subst i
    exact zero
  | cons r rs ih =>
    rw [chain,Bool.and_eq_true,decide_eq_true_eq] at chainOk
    obtain ⟨⟨rfl,lt⟩,rest⟩ := chainOk
    exact Span.append ⟨by omega,tight _ (by simp)⟩
      (ih rest (fun r hr => tight _ (List.mem_cons_of_mem _ hr)))

/-- If both extrema boxes agree, every intermediate start has this exact hull. -/
theorem interval {r : Profile}
    (outer : Span w T r.lo (p+(r.stop-1)) r.box)
    (inner : Span w T (r.stop-1) (p+r.lo) r.box)
    (atStart : member r k) :
    Hull w (T+k) p r.box := by
  unfold member at atStart
  constructor
  · intro n hn
    rw [show T+k+n = T+r.lo+(k+n-r.lo) by omega]
    exact outer.2.cover _ (by omega)
  intro R closed hits
  apply inner.2.minimal _ closed
  intro n hn
  rw [show T+(r.stop-1)+n = T+k+(r.stop-1+n-k) by omega]
  exact hits _ (by omega)

end AtlasFrontier.Short2500Wide.Hulls
