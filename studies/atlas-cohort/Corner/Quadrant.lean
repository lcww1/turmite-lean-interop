import Pair259.Grow

/-! Rectangular certificates on a northeast translating tail. At the certificate
time E of a blank walk, no additional condition is imposed on the tape
outside the quadrant. The departures determine the required extent. -/
namespace AtlasFrontier.Rectangle
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
variable {w : Word} {E T p : Nat} {d : Cell} {W U : Panel}

def NE (W : Panel) (z : Cell) : Prop := W.west ≤ z.1 ∧ W.south ≤ z.2

private theorem fixed (inside : ∀ j, j < p → U.Inside (orbit w (T+j)).cell)
    (z : Cell) (off : ¬ U.Inside z) (j : Nat) (hj : j ≤ p) :
    (orbit w (T+j)).symbols z = (orbit w T).symbols z := by
  induction j with
  | zero => rfl
  | succ i ih =>
    have ne : z ≠ (orbit w (T+i)).cell := fun h => off (h.symm ▸ inside i hj)
    rw [Nat.add_succ,orbit,step]
    simpa only [ne,ite_false] using ih (by omega)

private theorem east_bound (w : Word) (T : Nat) :
    ∃ N : Int, ∀ z : Cell, N < z.1 → (orbit w T).symbols z = 0 := by
  induction T with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max n (orbit w t).cell.1,?_⟩
    intro z hz
    have ne : z ≠ (orbit w t).cell := by intro eq; rw [eq] at hz; omega
    simp only [orbit,step,ne,ite_false,h z (by omega)]

private theorem ne_shift (hx : 0 ≤ d.1) (hy : 0 ≤ d.2) {z : Cell} (h : NE W z)
    (k : Nat) : NE W (shift d k z) := by
  have := Int.mul_nonneg (Int.natCast_nonneg k) hx
  have := Int.mul_nonneg (Int.natCast_nonneg k) hy
  simp only [NE,shift] at *
  omega

/-- The leading and ahead conditions follow from equality on the quadrant,
finite support and the absence of writes outside the new panel. -/
theorem of_quadrant (hp : 0 < p) (hx : 0 < d.1) (hy : 0 ≤ d.2)
    (h : Matches (NE W) d 1 (orbit w (T+p)) (orbit w T))
    (sub : ∀ z, U.Inside z → NE W z)
    (inside : ∀ j, j < p → U.Inside (orbit w (T+j)).cell) :
    Rectangle w T p d U := by
  obtain ⟨N,bound⟩ := east_bound w T
  have zero (z : Cell) (hz : U.Inside z) (fuel k : Nat)
      (far : N < (shift d k z).1 + fuel) (out : ¬ U.Inside (shift d k z)) :
      (orbit w T).symbols (shift d k z) = 0 := by
    induction fuel generalizing k with
    | zero => exact bound _ (by omega)
    | succ n ih =>
      have a := ne_shift (Int.le_of_lt hx) hy (sub z hz) k
      have off : ¬ U.Inside (shift d (k+1) z) := by
        have le := ne_shift (Int.le_of_lt hx) hy (W := U) (z := z) ⟨hz.1,hz.2.2.1⟩ k
        rw [← next_shift]
        simp only [Panel.Inside,NE,shift,Int.ofNat_one,Int.one_mul] at out le ⊢
        omega
      have eq := h.field _ a
      rw [next_shift,fixed inside _ off p (by omega)] at eq
      apply eq.symm.trans
      apply ih (k+1) _ off
      rw [← next_shift]
      simp [shift] at far ⊢
      omega
  have ahead (z : Cell) (hz : U.Inside z) (k : Nat) :=
    zero z hz (N - (shift d k z).1 + 1).toNat k (by omega)
  refine ⟨hp,by intro eq; rw [eq] at hx; contradiction,inside,h.cell,h.heading,
    fun z hz _ => h.field z (sub z hz),?_,ahead⟩
  intro z hz off
  have eq := h.field z (sub z hz)
  rw [fixed inside _ off p (by omega)] at eq
  exact eq.symm.trans (ahead z hz 1 off)

theorem quadrant_matches (r : Rectangle w E p d W) (hx : 0 ≤ d.1) (hy : 0 ≤ d.2)
    (clear : ClearNE w E W) (ht : E ≤ T) (m : Nat) :
    Matches (NE W) d m (orbit w (T+p*m)) (orbit w T) := by
  have active (t : Nat) (lo : E ≤ t) : NE W (orbit w t).cell := by
    let n := (t-E)/p
    let i := (t-E)%p
    have hi : i < p := Nat.mod_lt _ r.positive
    have eq : t = E+(p*n+i) := by
      have := Nat.mod_add_div (t-E) p
      unfold n i
      omega
    have x := r.inside i hi
    rw [eq,(r.propagate_all n i (by omega)).cell]
    exact ne_shift hx hy ⟨x.1,x.2.2.1⟩ n
  have once (t : Nat) (lo : E ≤ t) :
      Matches (NE W) d 1 (orbit w (t+p)) (orbit w t) := by
    induction lo with
    | refl =>
      refine ⟨r.cell,r.heading,?_⟩
      intro z hz
      by_cases mem : W.Inside z
      · have eq := (r.propagate_all 1 0 (by omega)).field z ⟨z,0,mem,by simp⟩
        rwa [Nat.mul_one,Nat.add_zero,Nat.add_zero] at eq
      · have off : ¬ W.Inside (shift d 1 z) := by
          simp [Panel.Inside,NE,shift] at hz mem ⊢
          omega
        have a := ne_shift hx hy hz 1
        rw [fixed r.inside _ off p (by omega),clear _ a.1 a.2 off,clear _ hz.1 hz.2 mem]
    | @step t ht ih =>
      rw [show t+1+p=t+p+1 by omega]
      exact step_matches w ih (active t ht)
  induction m with
  | zero => simp; exact ⟨by simp,rfl,by simp⟩
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    have next := once (T+p*m) (by omega)
    refine ⟨by rw [next.cell,ih.cell,next_shift],next.heading.trans ih.heading,?_⟩
    intro z hz
    rw [← next_shift,next.field _ (ne_shift hx hy hz m),ih.field _ hz]

/-- Any positive multiple at any later start. No upper bound on panel size
or period, and no condition on the new panel apart from location and cover. -/
theorem of_cover (r : Rectangle w E p d W) (hx : 0 < d.1) (hy : 0 ≤ d.2)
    (clear : ClearNE w E W) (ht : E ≤ T) {m : Nat} (hm : 0 < m)
    (sub : ∀ z, U.Inside z → NE W z)
    (inside : ∀ j, j < p*m → U.Inside (orbit w (T+j)).cell) :
    Rectangle w T (p*m) ((m:Int)*d.1,(m:Int)*d.2) U := by
  have pos : 0 < (m:Int) := by omega
  refine of_quadrant (Nat.mul_pos r.positive hm) (Int.mul_pos pos hx)
    (Int.mul_nonneg (Int.le_of_lt pos) hy) ?_ sub inside
  have h := r.quadrant_matches (Int.le_of_lt hx) hy clear ht m
  exact ⟨by simpa [shift] using h.cell,h.heading,fun z hz => by simpa [shift] using h.field z hz⟩

end AtlasFrontier.Rectangle
