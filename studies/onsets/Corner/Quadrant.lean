module

public import Corner.Region
public import Pair259.Grow

@[expose] public section


/-! Rectangular certificates on a northeast translating tail. At the certificate
time E of a blank walk, no additional condition is imposed on the tape
outside the quadrant. The departures determine the required extent. -/
namespace AtlasFrontier.Rectangle
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
variable {w : Word} {E T p : Nat} {d : Cell} {W U : Panel}

def NE (W : Panel) (z : Cell) : Prop := W.west ≤ z.1 ∧ W.south ≤ z.2

private theorem ne_shift (hx : 0 ≤ d.1) (hy : 0 ≤ d.2) {z : Cell} (h : NE W z)
    (k : Nat) : NE W (shift d k z) := by
  have := Int.mul_nonneg (Int.natCast_nonneg k) hx
  have := Int.mul_nonneg (Int.natCast_nonneg k) hy
  simp only [NE,shift] at *
  omega

private theorem northEast (hx : 0 ≤ d.1) (hy : 0 ≤ d.2) (clear : ClearNE w E W) :
    Region w E d W (NE W) := by
  refine ⟨fun _ hz => ⟨hz.1,hz.2.2.1⟩,fun _ h => ne_shift hx hy h,?_,
    fun z h => clear z h.1 h.2⟩
  intro z hz mem
  simp [Panel.Inside,NE,shift] at hz mem ⊢
  omega

/-- The leading and ahead conditions follow from equality on the quadrant,
finite support and the absence of writes outside the new panel. -/
theorem of_quadrant (hp : 0 < p) (hx : 0 < d.1) (hy : 0 ≤ d.2)
    (h : Matches (NE W) d 1 (orbit w (T+p)) (orbit w T))
    (sub : ∀ z, U.Inside z → NE W z)
    (inside : ∀ j, j < p → U.Inside (orbit w (T+j)).cell) :
    Rectangle w T p d U := by
  exact of_region hp (by intro eq; rw [eq] at hx; contradiction)
    (fun _ a => ne_shift (Int.le_of_lt hx) hy a) h sub inside

theorem quadrant_matches (r : Rectangle w E p d W) (hx : 0 ≤ d.1) (hy : 0 ≤ d.2)
    (clear : ClearNE w E W) (ht : E ≤ T) (m : Nat) :
    Matches (NE W) d m (orbit w (T+p*m)) (orbit w T) := by
  exact r.region_matches (northEast hx hy clear) ht m

/-- Any positive multiple at any later start. No upper bound on panel size
or period, and no condition on the new panel apart from location and cover. -/
theorem of_cover (r : Rectangle w E p d W) (hx : 0 < d.1) (hy : 0 ≤ d.2)
    (clear : ClearNE w E W) (ht : E ≤ T) {m : Nat} (hm : 0 < m)
    (sub : ∀ z, U.Inside z → NE W z)
    (inside : ∀ j, j < p*m → U.Inside (orbit w (T+j)).cell) :
    Rectangle w T (p*m) ((m:Int)*d.1,(m:Int)*d.2) U := by
  exact r.of_region_cover (northEast (Int.le_of_lt hx) hy clear) ht hm sub inside

end AtlasFrontier.Rectangle
