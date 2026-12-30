import GapReturn.Windows

/-! Obtain the exact hull of a longer block from the one-period hull.
Both components of the southeast drift may have arbitrary magnitudes. -/
namespace AtlasFrontier.LastFailure.GapReturn
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false

def southeast (dx dy : Nat) : Cell := (dx,-(dy:Int))

/-- Enclose m successive copies from cycle k onwards. -/
def block (B : Panel) (dx dy k m : Nat) : Panel :=
  ⟨B.west + (k*dx:Nat), B.south - (k*dy:Nat) - ((m-1)*dy:Nat),
   B.width+(m-1)*dx, B.height+(m-1)*dy⟩

theorem hull_block {w : Word} {T p dx dy : Nat} {B : Panel}
    (tr : Translation.Events w (southeast dx dy) p T) (hp : 0 < p)
    (h : Hull w T p B) (k m : Nat) (hm : 0 < m) :
    Hull w (T+p*k) (p*m) (block B dx dy k m) := by
  let d := southeast dx dy
  have eq (i j : Nat) :
      (orbit w (T+p*k+(p*j+i))).cell = shift d (k+j) (orbit w (T+i)).cell := by
    rw [show T+p*k+(p*j+i) = T+i+p*(k+j) by rw [Nat.mul_add];omega]
    exact congrArg Reading.cell (repeat_observe tr _ (by omega) _)
  constructor
  · intro t ht
    let i := t%p
    let j := t/p
    have hj : j < m := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.mul_comm] at ht)
    have x := Nat.mul_le_mul_right dx (show j ≤ m-1 by omega)
    have y := Nat.mul_le_mul_right dy (show j ≤ m-1 by omega)
    have b := h.cover i (Nat.mod_lt _ hp)
    have time : t = p*j+i := by rw [Nat.add_comm];exact (Nat.mod_add_div _ _).symm
    rw [time,eq]
    simp only [Panel.Inside,block,shift,d,southeast,Int.natCast_add,Int.natCast_mul,
      Int.add_mul,Int.mul_neg] at b ⊢
    simp only [← Int.natCast_mul]
    omega
  intro R closed hit z hz
  have copy (j : Nat) (hj : j < m) (x : Cell) (hx : B.Inside x) : R (shift d (k+j) x) := by
    apply h.minimal (fun y => R (shift d (k+j) y)) _ _ _ hx
    · intro a b c e v ha hb hc he hv
      apply closed _ _ _ _ _ ha hb hc he
      simp only [Between,shift] at hv ⊢
      omega
    intro i hi
    rw [← eq]
    have le := Nat.mul_le_mul_left p (show j+1 ≤ m from hj)
    rw [Nat.mul_succ] at le
    exact hit _ (by omega)
  have corner : B.Inside (B.west,B.south) ∧
      B.Inside (B.west+B.width-1,B.south+B.height-1) := by
    have mem := h.cover 0 hp
    simp only [Panel.Inside] at *
    omega
  apply closed _ _ _ _ z (copy 0 hm _ corner.1) (copy (m-1) (by omega) _ corner.2)
    (copy (m-1) (by omega) _ corner.1) (copy 0 hm _ corner.2)
  simp only [Between,Panel.Inside,block,shift,d,southeast,Int.natCast_add,Int.natCast_mul,
    Int.add_mul,Int.mul_neg,Nat.add_zero] at hz ⊢
  omega

end AtlasFrontier.LastFailure.GapReturn
