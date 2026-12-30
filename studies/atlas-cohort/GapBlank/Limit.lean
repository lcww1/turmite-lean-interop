import GapBlank.Stable
import GapReturn.Exterior

/-! A bound on the last possible return of gaps on a fixed blank walk.
For a sufficiently long lag, a successful rectangle at S forces success
at every later start, for every positive multiple of the base period. -/
namespace AtlasFrontier.LastFailure.GapBlank
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {w : Word} {T S A p m n : Nat} {d z : Cell} {U V W : Panel}

/-- Strip or quadrant extending the box in the moving directions. -/
def Forward (U : Panel) (d z : Cell) : Prop :=
  (0 ≤ d.1 → U.west ≤ z.1) ∧ (d.1 ≤ 0 → z.1 < U.west+U.width) ∧
  (0 ≤ d.2 → U.south ≤ z.2) ∧ (d.2 ≤ 0 → z.2 < U.south+U.height)

theorem forward_closed (U : Panel) (d : Cell) : BoxClosed (Forward U d) := by
  intro a b c e z ha hb hc he hz
  simp only [Forward,Between] at *
  omega

theorem moves (h : Forward U d z) (k : Nat) : Forward U d (shift d k z) := by
  obtain ⟨l,r,b,t⟩ := h
  refine ⟨fun x => ?_,fun x => ?_,fun y => ?_,fun y => ?_⟩
  · exact Int.le_trans (l x) (Int.le_add_of_nonneg_right (Int.mul_nonneg (Int.natCast_nonneg k) x))
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) x
    simp only [shift]
    omega
  · exact Int.le_trans (b y) (Int.le_add_of_nonneg_right (Int.mul_nonneg (Int.natCast_nonneg k) y))
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) y
    simp only [shift]
    omega

theorem forward (h : Sweep U d z) : Forward U d z := by
  obtain ⟨x,k,hx,rfl⟩ := h
  exact moves (by simp only [Panel.Inside,Forward] at *;omega) k

theorem later (tr : Translation.Events w d p T) (hp : 0 < p) (hm : 0 < m)
    (ht : T ≤ S) (hs : S ≤ A) (h : Hull w S (p*m) U) (g : Hull w A (p*n) W)
    (mem : Sweep W (scale d n) z) : Forward U d z := by
  obtain ⟨x,k,hx,rfl⟩ := mem
  rw [scaled]
  apply moves
  refine g.minimal _ (forward_closed U d) (fun i _ => forward ?_) x hx
  exact GapReturn.covered (T := S) (fun t h' => tr t (by omega)) hp
    (fun j hj => h.cover j (Nat.lt_of_lt_of_le hj (Nat.le_mul_of_pos_right p hm))) _ (by omega)

private theorem axis {x a b v u h : Int} {k m : Nat}
    (lo : 0 ≤ v → a ≤ x) (hi : v ≤ 0 → x < b)
    (start : 0 ≤ v → u ≤ h) (stop : v ≤ 0 → h < u+m)
    (l : a ≤ h + ((m-1:Nat):Int)*v) (r : h + ((m-1:Nat):Int)*v < b)
    (left : u ≤ x + (k:Int)*v) (right : x + (k:Int)*v < u+m) : a ≤ x ∧ x < b := by
  by_cases pos : 0 < v
  · have h₁ := Int.mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ v by omega)
    have h₂ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) (Int.natCast_nonneg (m-1))
    rw [Int.mul_one] at h₂
    omega
  by_cases neg : v < 0
  · have h₁ := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (show v ≤ 0 by omega)
    have h₂ := Int.mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) (Int.natCast_nonneg (m-1))
    rw [Int.mul_neg_one] at h₂
    omega
  omega

/-- Once the lag spans the history box, a cell in the forward strip with
any translate in the history box must already belong to this lag's hull. -/
theorem capture (tr : Translation.Events w d p T) (hp : 0 < p) (ht : T ≤ S)
    (hist : Hull w 0 (T+p) V) (big : max V.width V.height ≤ m)
    (h : Hull w S (p*m) U) (hz : Forward U d z) (k : Nat)
    (mem : V.Inside (shift d k z)) : U.Inside z := by
  have early (i : Nat) (hi : i < p) : V.Inside (orbit w (T+i)).cell := by
    simpa using hist.cover (T+i) (by omega)
  have src := forward (GapReturn.covered tr hp early S ht)
  have ends (n : Nat) (hn : n ≤ m) (pos : 0 < n) :
      U.Inside (shift d (n-1) (orbit w S).cell) := by
    have eq : (orbit w (S+p*(n-1))).cell = shift d (n-1) (orbit w S).cell :=
      congrArg Reading.cell (repeat_observe tr S ht _)
    rw [← eq]
    exact h.cover _ (Nat.mul_lt_mul_of_pos_left (by omega) hp)
  obtain ⟨a,b,c,e⟩ := src
  obtain ⟨l,r,j,t⟩ := hz
  obtain ⟨q₁,q₂,q₃,q₄⟩ := mem
  have x := ends V.width (by omega) (by omega)
  have y := ends V.height (by omega) (by omega)
  exact ⟨(axis l r a b x.1 x.2.1 q₁ q₂).1,(axis l r a b x.1 x.2.1 q₁ q₂).2,
    axis j t c e y.2.2.1 y.2.2.2 q₃ q₄⟩

theorem off_blank (miss : ∀ i, i < T → (orbit w i).cell ≠ z) : (orbit w T).symbols z = 0 := by
  induction T with
  | zero => rfl
  | succ i ih =>
    have ne := Ne.symm (miss i (by omega))
    rw [orbit,step]
    simpa only [ne,ite_false] using ih (fun j hj => miss j (by omega))

attribute [local irreducible] orbit

/-- No positive lag can fail later if one sufficiently large lag succeeds. -/
theorem permanent (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    (hist : Hull w 0 (T+p) V) (big : max V.width V.height ≤ m)
    (hm : 0 < m) (ht : T ≤ S) (ok : Good w S (p*m) (scale d m))
    (hs : S ≤ A) (hn : 0 < n) : Good w A (p*n) (scale d n) := by
  obtain ⟨U,h⟩ := hull_exists w S (Nat.mul_pos hp hm)
  obtain ⟨W,g⟩ := hull_exists w A (Nat.mul_pos hp hn)
  apply (criterion tr hp hd hn (by omega) g).mpr
  intro z hz
  by_cases mem : U.Inside z
  · exact (criterion tr hp hd hm ht h).mp ok _ ⟨z,0,mem,by simp⟩
  have zero (t : Nat) (ht' : t ≤ T+p) (k : Nat) :
      (orbit w t).symbols (shift d k z) = 0 := by
    apply off_blank
    intro i hi eq
    apply mem
    apply capture tr hp ht hist big h (later tr hp hm ht hs h g hz) k
    rw [← eq]
    simpa using hist.cover i (by omega)
  have agree : GapReturn.Agrees w T p d z :=
    fun j => (zero _ (by omega) (j+1)).trans (zero _ (by omega) j).symm
  simpa using (regular_rays tr).mp agree 0

/-- Beyond a fixed multiplier bound, all schedules coincide and have
no interruption after their first success. No primitivity is needed. -/
theorem finite_bound (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0)) :
    ∃ M, ∀ m, M ≤ m → ∀ S, T ≤ S →
      (Good w S (p*m) (scale d m) ↔ ∀ A, S ≤ A → ∀ n, 0 < n → Good w A (p*n) (scale d n)) := by
  obtain ⟨V,hist⟩ := hull_exists w 0 (show 0 < T+p by omega)
  refine ⟨max 1 (max V.width V.height),?_⟩
  intro m big S ht
  exact ⟨fun ok _ hs _ hn => permanent tr hp hd hist (by omega) (by omega) ht ok hs hn,
    fun every => every S (by omega) m (by omega)⟩

end AtlasFrontier.LastFailure.GapBlank
