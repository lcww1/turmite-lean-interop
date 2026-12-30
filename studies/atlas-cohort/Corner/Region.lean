import Eleven.Rectangle

/-! Propagate a full rectangle through any forward-invariant region
with a blank exterior. No sign or coprimality assumptions on the drift. -/
namespace AtlasFrontier.Rectangle
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
variable {w : Word} {E T p : Nat} {d : Cell} {W U : Panel} {R : Cell → Prop}

private theorem fixed (inside : ∀ j, j < p → U.Inside (orbit w (T+j)).cell)
    (z : Cell) (off : ¬ U.Inside z) (j : Nat) (hj : j ≤ p) :
    (orbit w (T+j)).symbols z = (orbit w T).symbols z := by
  induction j with
  | zero => rfl
  | succ i ih =>
    have ne : z ≠ (orbit w (T+i)).cell := fun h => off (h.symm ▸ inside i hj)
    rw [Nat.add_succ,orbit,step]
    simpa only [ne,ite_false] using ih (by omega)

/-- Only finitely many cells have been written at a finite time. -/
theorem eventually_zero (w : Word) (T : Nat) (moves : d ≠ (0,0)) (z : Cell) :
    ∃ M : Nat, ∀ k, M ≤ k → (orbit w T).symbols (shift d k z) = 0 := by
  have inj (i j : Nat) (h : shift d i z = shift d j z) : i = j := by
    simp [shift,Int.mul_comm] at h
    apply Int.ofNat_inj.mp
    by_cases x : d.1 = 0
    · exact Int.eq_of_mul_eq_mul_left (fun y => moves (Prod.ext x y)) (by simpa [Int.mul_comm] using h.2)
    exact Int.eq_of_mul_eq_mul_left x (by simpa [Int.mul_comm] using h.1)
  induction T with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨m,h⟩ := ih
    have last : ∃ n : Nat, ∀ k, n ≤ k → shift d k z ≠ (orbit w t).cell := by
      by_cases hit : ∃ j, shift d j z = (orbit w t).cell
      · obtain ⟨j,e⟩ := hit
        exact ⟨j+1,fun k hk eq => Nat.ne_of_lt hk (inj j k (e.trans eq.symm))⟩
      exact ⟨0,fun k _ eq => hit ⟨k,eq⟩⟩
    obtain ⟨n,g⟩ := last
    exact ⟨max m n,fun k hk => by simp only [orbit,step,g k (by omega),ite_false,h k (by omega)]⟩

/-- Outside a panel covering every write, equality to the next point
on a ray forces zero by finite support. -/
theorem of_region (hp : 0 < p) (moves : d ≠ (0,0))
    (forward : ∀ z, R z → ∀ n, R (shift d n z))
    (h : Matches R d 1 (orbit w (T+p)) (orbit w T))
    (sub : ∀ z, U.Inside z → R z)
    (inside : ∀ j, j < p → U.Inside (orbit w (T+j)).cell) :
    Rectangle w T p d U := by
  have ahead (z : Cell) (hz : U.Inside z) (k : Nat) (off : ¬ U.Inside (shift d k z)) :
      (orbit w T).symbols (shift d k z) = 0 := by
    obtain ⟨M,bound⟩ := eventually_zero w T moves z
    suffices aux : ∀ a j : Nat, M ≤ j+a → ¬ U.Inside (shift d j z) →
        (orbit w T).symbols (shift d j z) = 0 from aux M k (by omega) off
    intro a
    induction a with
    | zero => exact fun j hj _ => bound _ hj
    | succ a ih =>
      intro j hj out
      have out' : ¬ U.Inside (shift d (j+1) z) := by
        rw [← next_shift]
        exact fun e => out (adjacent _ hz e)
      have eq := h.field _ (forward z (sub z hz) j)
      rw [next_shift,fixed inside _ out' p (by omega)] at eq
      exact eq.symm.trans (ih (j+1) (by omega) out')
  refine ⟨hp,moves,inside,h.cell,h.heading,
    fun z hz _ => h.field z (sub z hz),?_,ahead⟩
  intro z hz off
  have eq := h.field z (sub z hz)
  rw [fixed inside _ off p (by omega)] at eq
  exact eq.symm.trans (ahead z hz 1 off)

/-- A region containing the panel, closed under forward drift, with
no entry from its exterior strip into the panel. -/
structure Region (w : Word) (E : Nat) (d : Cell) (W : Panel) (R : Cell → Prop) : Prop where
  sub : ∀ z, W.Inside z → R z
  forward : ∀ z, R z → ∀ n, R (shift d n z)
  outside : ∀ z, R z → ¬ W.Inside z → ¬ W.Inside (shift d 1 z)
  clear : ∀ z, R z → ¬ W.Inside z → (orbit w E).symbols z = 0

theorem region_active (r : Rectangle w E p d W) (reg : Region w E d W R)
    (t : Nat) (lo : E ≤ t) : R (orbit w t).cell := by
  let n := (t-E)/p
  let i := (t-E)%p
  have hi : i < p := Nat.mod_lt _ r.positive
  have eq : t = E+(p*n+i) := by
    have := Nat.mod_add_div (t-E) p
    unfold n i
    omega
  have x := r.inside i hi
  rw [eq,(r.propagate_all n i (by omega)).cell]
  exact reg.forward _ (reg.sub _ x) n

theorem region_matches (r : Rectangle w E p d W) (reg : Region w E d W R)
    (ht : E ≤ T) (m : Nat) :
    Matches R d m (orbit w (T+p*m)) (orbit w T) := by
  have once (t : Nat) (lo : E ≤ t) :
      Matches R d 1 (orbit w (t+p)) (orbit w t) := by
    induction lo with
    | refl =>
      refine ⟨r.cell,r.heading,?_⟩
      intro z hz
      by_cases mem : W.Inside z
      · have eq := (r.propagate_all 1 0 (by omega)).field z ⟨z,0,mem,by simp⟩
        rwa [Nat.mul_one,Nat.add_zero,Nat.add_zero] at eq
      · have off := reg.outside z hz mem
        rw [fixed r.inside _ off p (by omega),reg.clear _ (reg.forward _ hz 1) off,reg.clear _ hz mem]
    | @step t ht ih =>
      rw [show t+1+p=t+p+1 by omega]
      exact step_matches w ih (r.region_active reg t ht)
  induction m with
  | zero => simp; exact ⟨by simp,rfl,by simp⟩
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    have next := once (T+p*m) (by omega)
    refine ⟨by rw [next.cell,ih.cell,next_shift],next.heading.trans ih.heading,?_⟩
    intro z hz
    rw [← next_shift,next.field _ (reg.forward _ hz m),ih.field _ hz]

theorem of_region_cover (r : Rectangle w E p d W) (reg : Region w E d W R)
    (ht : E ≤ T) {m : Nat} (hm : 0 < m)
    (sub : ∀ z, U.Inside z → R z)
    (inside : ∀ j, j < p*m → U.Inside (orbit w (T+j)).cell) :
    Rectangle w T (p*m) ((m:Int)*d.1,(m:Int)*d.2) U := by
  have nz : (m:Int) ≠ 0 := by omega
  have moves : ((m:Int)*d.1,(m:Int)*d.2) ≠ (0,0) := by
    intro eq
    simp [Int.mul_eq_zero] at eq
    exact r.moves (Prod.ext (by simp_all) (by simp_all))
  refine of_region (R := R) (Nat.mul_pos r.positive hm) moves ?_ ?_ sub inside
  · intro z hz n
    simpa [shift,Int.natCast_mul,Int.mul_assoc] using reg.forward z hz (n*m)
  · have h := r.region_matches reg ht m
    exact ⟨by simpa [shift] using h.cell,h.heading,fun z hz => by simpa [shift] using h.field z hz⟩

end AtlasFrontier.Rectangle
