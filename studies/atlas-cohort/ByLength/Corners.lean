import ByLength.Geometry
import ByLength.Period22280Hulls

/-! In the diagonal walk the corner obstruction regions are
absent from every certified piece of the period. -/
namespace AtlasFrontier.ByLength.LLLRRRLLRRRLRLRR
open TurmiteLean.Highways.Frontier Short350.Intervals LastFailure Short2500Wide
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

def fitsBox (p : Profile) (k : Int) := decide (
  (124-k ≤ p.box.west ∨ -281+k ≤ p.box.south) ∧
  (p.box.west + p.box.width ≤ 173-k ∨ p.box.south + p.box.height ≤ -242+k))

def avoids (p : Profile) := fitsBox p 21 && fitsBox p 14 && fitsBox p 28

theorem away : (Rolling.parts runs).all avoids = true := by decide +kernel

theorem clear_corners {r : Short16.Entry} (hc : r.c = claim)
    (tight : Tight claim.word claim.obs (Rolling.parts runs))
    (i : Nat) (hi : i < r.c.lag) : ClearCorners (site r i) := by
  rw [hc] at hi
  obtain ⟨v,mem,hit⟩ := at_index coverage (Nat.zero_le i) hi
  have corners := List.all_eq_true.mp away v mem
  simp only [avoids,fitsBox,Bool.and_eq_true,decide_eq_true_eq] at corners
  unfold member at hit
  have point : v.box.Inside (site r i) := by
    unfold site
    rw [hc, show claim.obs+i = claim.obs+v.lo+(i-v.lo) by omega]
    exact (tight v mem).cover _ (by change i < 22280 at hi; omega)
  simp only [ClearCorners,Fits]
  unfold Panel.Inside at point
  omega

end AtlasFrontier.ByLength.LLLRRRLLRRRLRLRR
