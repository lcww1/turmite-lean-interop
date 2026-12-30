import GapReturn.Exterior
import GapReturn.FourGeometry

/-! Exact extra data needed by the large boxes of Four, without
assuming any successful starts or listing a global set of marks. -/
namespace AtlasFrontier.LastFailure.Four
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

private def beyond (z : Cell) : Prop := -89 ≤ z.1 ∧ z.2 ≤ -292

private theorem first : (path.all fun z => decide (broad.Inside z ∧ z.2 ≤ -280)) = true :=
  by decide +kernel

private theorem above : (sites.all fun z => decide (-291 ≤ z.2)) = true := by decide +kernel

variable {T i m : Nat} {B : Panel} (hit : Arrival T)
include hit

/-- From cycle four on, every departure lies below every local conflict.
Hence all the extra information required at any such start and multiplier
is exactly blankness of the new sweep outside the original sweep. -/
theorem exterior (hm : 0 < m) (late : 1240 ≤ i)
    (h : Hull band.word (T+i) (310*m) B) :
    Works T m i ↔ ∀ z, Sweep B (scale band.drift m) z →
      ¬ Sweep broad band.drift z → BlankAt T z := by
  obtain ⟨walk,inv,tr⟩ := evidence hit
  have mem (j : Nat) (small : j < 310) :
      broad.Inside (orbit band.word (T+j)).cell ∧ (orbit band.word (T+j)).cell.2 ≤ -280 := by
    have bound : j < path.length := by rw [walk.1];exact small
    rw [← walk.2 j bound]
    exact of_decide_eq_true (List.all_eq_true.mp first _ (List.getElem_mem bound))
  refine GapReturn.exterior tr (by decide) (by decide) (fun j hj => (mem j hj).1)
    hm (Nat.le_add_right _ _) h beyond ?_ ?_ ?_ ?_
  · intro z hz k
    simp only [beyond,shift,band] at *
    omega
  · intro z hz next
    simp only [beyond,Panel.Inside,shift,band,broad] at *
    omega
  · intro z hz included
    apply Classical.byContradiction
    intro bad
    have := of_decide_eq_true (List.all_eq_true.mp above z ((inv z included).mpr bad))
    unfold beyond at hz
    omega
  apply h.minimal
  · intro a b c e z ha hb hc he hz
    simp only [beyond,Between] at *
    omega
  intro j _
  let r := (i+j)%310
  let k := (i+j)/310
  have time : T+i+j = T+r+310*k := by
    have := Nat.mod_add_div (i+j) 310
    unfold r k;omega
  have eq : (orbit band.word (T+i+j)).cell = shift band.drift k (orbit band.word (T+r)).cell :=
    (congrArg (fun n => (orbit band.word n).cell) time).trans
      (congrArg Reading.cell (repeat_observe tr _ (by omega) k))
  have bounds := mem r (Nat.mod_lt _ (by decide))
  have far : 4 ≤ k := by unfold k;omega
  rw [eq]
  simp only [beyond,shift,Panel.Inside,band,broad] at bounds ⊢
  omega

/-- The first reappearing gap at multiplier forty. This equivalence
assumes just the original local entrance, even if the gap is absent. -/
theorem exterior40 :
    Works T 40 4494 ↔ ∀ z, Sweep ⟨-45,-453,127,131⟩ (120,-120) z →
      ¬ Sweep broad (3,-3) z → BlankAt T z :=
  exterior hit (m := 40) (i := 4494) (B := ⟨-45,-453,127,131⟩)
    (by decide) (by decide) (boxes hit (by decide) (by decide +kernel))

end AtlasFrontier.LastFailure.Four
