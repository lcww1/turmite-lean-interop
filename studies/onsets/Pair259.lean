module

public import Pair259.Common
public import Pair259.Minimality

@[expose] public section


/-! The two first rectangles coincide. A single larger rectangle can
certify both rules for an arbitrarily long finite interval of starts. -/
namespace AtlasFrontier.Pair
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open AtlasFrontier.Verified
set_option autoImplicit false

/-- A shared physical window. Allow the two certificates to choose
their own lags and drift vectors independently. -/
def Shared (T : Nat) (W : Panel) : Prop :=
  (∃ p v, Rectangle short T p v W) ∧ (∃ q u, Rectangle long T q u W)

theorem Both.shared {T : Nat} {W : Panel} (h : Both T W) : Shared T W :=
  ⟨⟨78,(1,1),h.1⟩,⟨82,(1,1),h.2⟩⟩

/-- Universal minimality in time, with simultaneous witnesses at
the two least translating periods. -/
theorem shared_iff (T : Nat) : (∃ W, Shared T W) ↔ 259 ≤ T := by
  constructor
  · rintro ⟨_,⟨_,_,r⟩,_⟩
    exact LLLLLLRRRRR.any_rectangle r
  · intro lo
    exact ⟨_,(shared_interval (T-259) T lo (by omega)).shared⟩

private theorem length_bound {T q : Nat} {v : Cell} {W : Panel} (lo : 259 ≤ T)
    (r : Rectangle short T q v W) : 78 ≤ q :=
  r.unit_lower rfl (fun t ht => common.1.readings t (by omega))

/-- In the lower bound, even the faster rule alone forces the entire
enlarged panel. Only two starts are needed. -/
theorem forced_extent {n : Nat} {W : Panel}
    (first : ∃ q v, Rectangle short 259 q v W)
    (last : ∃ q v, Rectangle short (259+78*n) q v W) :
    (∀ z, (Rectangle.grow tight n).Inside z → W.Inside z) ∧
    4+n ≤ W.width ∧ 7+n ≤ W.height ∧ (4+n)*(7+n) ≤ W.width*W.height := by
  obtain ⟨p,v,r⟩ := first
  obtain ⟨q,u,s⟩ := last
  have bound := length_bound (by omega) r
  have late := length_bound (by omega) s
  have a := r.inside 0 (by omega)
  have b := r.inside 23 (by omega)
  change W.Inside (LLLLLLRRRRR.track 259).cell at a
  change W.Inside (LLLLLLRRRRR.track 282).cell at b
  rw [same_pose.1] at a
  rw [LLLLLLRRRRR.forcing_departures.2] at b
  have c := s.inside 55 (by omega)
  rw [shifted_northeast n] at c
  simp only [Panel.Inside] at a b c
  have hw : 4+n ≤ W.width := by omega
  have hh : 7+n ≤ W.height := by omega
  refine ⟨?_,hw,hh,Nat.mul_le_mul hw hh⟩
  intro z hz
  simp [Rectangle.grow,tight,Panel.Inside] at hz ⊢
  omega

/-- For every n, the least common fixed box for the interval of starts
[259,259+78*n] is [2,5+n] × [−1,5+n]. Each start may choose its own
pair of certificates. The upper bound uses only the least lags. -/
theorem sharp_interval (n : Nat) :
    (∀ t, 259 ≤ t → t ≤ 259+78*n → Both t (Rectangle.grow tight n)) ∧
    ∀ W, (∀ t, 259 ≤ t → t ≤ 259+78*n → Shared t W) →
      (∀ z, (Rectangle.grow tight n).Inside z → W.Inside z) ∧
      4+n ≤ W.width ∧ 7+n ≤ W.height ∧ (4+n)*(7+n) ≤ W.width*W.height := by
  refine ⟨shared_interval n,?_⟩
  intro W h
  exact forced_extent (h 259 (Nat.le_refl _) (by omega)).1 (h _ (by omega) (Nat.le_refl _)).1

theorem first_shared :
    Both 259 tight ∧
    (∀ t W, Shared t W → 259 ≤ t) ∧
    ∀ W, Shared 259 W → (∀ z, tight.Inside z → W.Inside z) ∧
      28 ≤ W.width*W.height := by
  refine ⟨common,fun t W h => (shared_iff t).mp ⟨W,h⟩,?_⟩
  intro W h
  have b := forced_extent (n := 0) h.1 h.1
  exact ⟨b.1,b.2.2.2⟩

/-- No single finite panel covers an infinite tail of starts. -/
theorem no_permanent_box (W : Panel) (T : Nat) :
    ¬ ∀ t, T ≤ t → Shared t W := by
  intro h
  let n := T+(W.west+W.width).toNat
  obtain ⟨q,v,r⟩ := (h (259+78*n) (by unfold n; omega)).1
  have late := length_bound (by omega) r
  have c := r.inside 55 (by omega)
  rw [shifted_northeast n] at c
  simp only [Panel.Inside] at c
  unfold n at c
  omega

end AtlasFrontier.Pair
