import Corner.Region
import Corner.Tail

/-! Lag reduction for rectangular certificates. At the same start, any
certificate for a multiple can be reduced to the departure hull of a
single period if the single-period observations already translate. -/
namespace AtlasFrontier.Rectangle
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
variable {w : Word} {T p q m : Nat} {d v : Cell} {U W : Panel}

def Between (a b c e z : Cell) : Prop :=
  a.1 ≤ z.1 ∧ z.1 ≤ b.1 ∧ c.2 ≤ z.2 ∧ z.2 ≤ e.2

def BoxClosed (R : Cell → Prop) : Prop :=
  ∀ a b c e z, R a → R b → R c → R e → Between a b c e z → R z

theorem panel_closed (W : Panel) : BoxClosed W.Inside := by
  intro a b c e z ha hb hc he hz
  unfold Panel.Inside at ha hb hc he ⊢
  unfold Between at hz
  omega

/-- The inclusive bounding box of the departures, excluding the final arrival. -/
structure Hull (w : Word) (T p : Nat) (U : Panel) : Prop where
  cover : ∀ i, i < p → U.Inside (orbit w (T+i)).cell
  minimal : ∀ R, BoxClosed R → (∀ i, i < p → R (orbit w (T+i)).cell) →
    ∀ z, U.Inside z → R z

private theorem limits (f : Nat → Int) (pos : 0 < p) :
    ∃ a b, a < p ∧ b < p ∧ ∀ i, i < p → f a ≤ f i ∧ f i ≤ f b := by
  induction p with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨0,0,by decide,by decide,fun i hi => by rw [show i = 0 by omega]; simp⟩
    obtain ⟨a,b,ha,hb,hf⟩ := ih (by omega)
    refine ⟨if f n < f a then n else a,if f b < f n then n else b,
      by split <;> omega,by split <;> omega,?_⟩
    intro i hi
    by_cases last : i = n
    · subst i; split <;> split <;> omega
    have := hf i (by omega)
    split <;> split <;> omega

theorem hull_exists (w : Word) (T : Nat) (pos : 0 < p) : ∃ U, Hull w T p U := by
  let f := fun i => (orbit w (T+i)).cell
  obtain ⟨a,b,ha,hb,x⟩ := limits (fun i => (f i).1) pos
  obtain ⟨c,e,hc,he,y⟩ := limits (fun i => (f i).2) pos
  refine ⟨⟨(f a).1,(f c).2,((f b).1+1-(f a).1).toNat,((f e).2+1-(f c).2).toNat⟩,?_,?_⟩
  · intro i hi
    have := x i hi
    have := y i hi
    simp only [Panel.Inside,f] at *
    omega
  intro R closed hit z hz
  apply closed _ _ _ _ z (hit a ha) (hit b hb) (hit c hc) (hit e he)
  have := x a ha
  have := y c hc
  simp only [Between,Panel.Inside,f] at *
  omega

def Sweep (U : Panel) (d : Cell) (z : Cell) : Prop :=
  ∃ x k, U.Inside x ∧ z = shift d k x

/-- A matching pair stays matched. The region of initially agreeing
sites contains every write by persistence of conflicts. -/
theorem agreement (tr : Translation.Events w d p T) {z : Cell}
    (eq : (orbit w (T+p)).symbols (shift d 1 z) = (orbit w T).symbols z)
    (t : Nat) (ht : T ≤ t) :
    (orbit w (t+p)).symbols (shift d 1 z) = (orbit w t).symbols z := by
  let R := fun x => (orbit w (T+p)).symbols (shift d 1 x) = (orbit w T).symbols x
  suffices Matches R d 1 (orbit w (t+p)) (orbit w t) from this.field _ eq
  induction ht with
  | refl => exact ⟨congrArg Reading.cell (tr T (by omega)),
      congrArg Reading.heading (tr T (by omega)),fun _ h => h⟩
  | @step i hi ih =>
    rw [show i+1+p=i+p+1 by omega]
    apply step_matches w ih
    apply Classical.byContradiction
    intro bad
    apply conflict_persists (z := (orbit w i).cell) tr bad hi
    have e : (orbit w (i+p)).cell = shift d 1 (orbit w i).cell :=
      congrArg Reading.cell (tr i hi)
    rw [← e]
    exact congrArg Reading.symbol (tr i hi)

/-- No divisibility is needed here. A candidate rectangle controls each
pair of sites in its forward sweep at every shorter translating lag. -/
theorem sweep_agreement (r : Rectangle w T q v W) (tr : Translation.Events w d p T)
    (le : p ≤ q) {z : Cell} (hz : Sweep W v z) (hd : Sweep W v (shift d 1 z)) :
    (orbit w (T+p)).symbols (shift d 1 z) = (orbit w T).symbols z := by
  obtain ⟨a,x⟩ := eventually_zero w T r.moves z
  obtain ⟨b,y⟩ := eventually_zero w (T+p) r.moves (shift d 1 z)
  let k := a+b
  have comm : shift d 1 (shift v k z) = shift v k (shift d 1 z) := by
    apply Prod.ext <;> simp [shift] <;> omega
  have e := agreement tr (z := shift v k z)
    (by rw [comm,x k (by unfold k; omega),y k (by unfold k; omega)]) (T+q*k) (by omega)
  rw [comm,Nat.add_assoc T,(r.propagate_all k p le).field _ hd] at e
  exact e.trans ((r.propagate_all k 0 (by omega)).field _ hz)

theorem sweep_subset (r : Rectangle w T (p*m) ((m:Int)*d.1,(m:Int)*d.2) W)
    (tr : Translation.Events w d p T) (hm : 0 < m) (u : Hull w T p U)
    {z : Cell} (hz : Sweep U d z) : Sweep W ((m:Int)*d.1,(m:Int)*d.2) z := by
  obtain ⟨x,k,hx,rfl⟩ := hz
  let j := k % m
  have hj : j < m := Nat.mod_lt _ hm
  refine ⟨shift d j x,k/m,?_,?_⟩
  · apply u.minimal (fun c => W.Inside (shift d j c)) _ _ x hx
    · intro a b c e z ha hb hc he h
      apply panel_closed W _ _ _ _ _ ha hb hc he
      simp only [Between,shift] at h ⊢
      omega
    intro i hi
    have lt := Nat.mul_le_mul_left p (show j+1 ≤ m from hj)
    rw [Nat.mul_succ] at lt
    have h := r.inside (p*j+i) (by omega)
    rw [show T+(p*j+i) = T+i+p*j by omega] at h
    have y : (orbit w (T+i+p*j)).cell = shift d j (orbit w (T+i)).cell :=
      congrArg Reading.cell (repeat_observe tr (T+i) (by omega) j)
    rwa [y] at h
  · have split : (k:Int) = j + (k/m:Nat)*(m:Int) := by
      rw [Int.mul_comm,← Int.natCast_mul,← Int.natCast_add]
      exact congrArg Int.ofNat (Nat.mod_add_div k m).symm
    apply Prod.ext <;> simp only [shift,split,Int.add_mul,Int.mul_assoc,Int.add_assoc]

/-- Reduce the spatial and temporal extent at once. Taking multiples
cannot repair a failed first-period bounding box. -/
theorem reduce_lag (r : Rectangle w T (p*m) ((m:Int)*d.1,(m:Int)*d.2) W)
    (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    (hm : 0 < m) (u : Hull w T p U) : Rectangle w T p d U := by
  have fwd : ∀ z, Sweep U d z → ∀ n, Sweep U d (shift d n z) := by
    rintro _ ⟨z,i,hz,rfl⟩ n
    exact ⟨z,i+n,hz,by apply Prod.ext <;> simp [shift,Int.add_mul] <;> omega⟩
  refine of_region hp hd fwd ⟨congrArg Reading.cell (tr T (by omega)),
    congrArg Reading.heading (tr T (by omega)),?_⟩
    (fun z h => ⟨z,0,h,by simp⟩) u.cover
  intro z hz
  exact r.sweep_agreement tr (Nat.le_mul_of_pos_right _ hm)
    (r.sweep_subset tr hm u hz) (r.sweep_subset tr hm u (fwd _ hz 1))

/-- A sufficient condition in the other direction. If the translating
region is itself closed under bounding boxes, the tight hull works at
every later start and for every positive multiple. -/
theorem region_hull {R : Cell → Prop} {E : Nat}
    (r : Rectangle w E p d W) (reg : Region w E d W R) (closed : BoxClosed R)
    (ht : E ≤ T) (hm : 0 < m) (u : Hull w T (p*m) U) :
    Rectangle w T (p*m) ((m:Int)*d.1,(m:Int)*d.2) U :=
  r.of_region_cover reg ht hm (u.minimal _ closed
    (fun i _ => r.region_active reg (T+i) (by omega))) u.cover

end AtlasFrontier.Rectangle
