import GapReturn.Panels
import GapTypes.Four

/-! Consequences of Four.Arrival alone, uniformly in its entrance time.
Only the existing single period and one-period hull profile are checked. -/
namespace AtlasFrontier.LastFailure.Four
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
open GapReturn (hull_block block Unread Clear)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def Works (T m i : Nat) : Prop := Good band.word (T+i) (310*m) (scale band.drift m)
def EmptyRay (T m : Nat) (z : Cell) : Prop := Clear band.word T (scale band.drift m) z
def BlankAt (T : Nat) (z : Cell) : Prop := (orbit band.word T).symbols z = 0

private theorem faces : (plan.all fun g =>
    g.check broad 310 (path ++ path.map (shift band.drift 1))) = true := by decide +kernel

private theorem half : (path.all fun z => decide (z.1+z.2 ≤ -364)) = true := by decide +kernel

/-- Small deterministic certificate for a proposed block hull. -/
def boxCheck (m i : Nat) (B : Panel) := plan.any fun g =>
  let E := block g.box 3 3 (i/310) m
  decide (g.lo ≤ i%310 ∧ i%310 < g.stop ∧ E.west = B.west ∧ E.south = B.south ∧
    E.width = B.width ∧ E.height = B.height)

variable {T m i : Nat} {B : Panel} {z : Cell} (hit : Arrival T)
include hit

theorem boxes (hm : 0 < m) (ok : boxCheck m i B = true) :
    Hull band.word (T+i) (310*m) B := by
  obtain ⟨walk,_,tr⟩ := evidence hit
  obtain ⟨g,mem,cond⟩ := List.any_eq_true.mp ok
  obtain ⟨lo,hi,x,y,b,h⟩ := of_decide_eq_true cond
  have base := Profile.sound (walk.twice tr) (List.all_eq_true.mp faces g mem)
  have hull := hull_block (dx := 3) (dy := 3)
    (fun t ht => tr t (by omega)) (by decide) (base.2.2 _ lo hi).1 (i/310) m hm
  rw [Nat.add_assoc,Nat.mod_add_div] at hull
  have same : block g.box 3 3 (i/310) m = B := by
    have ext {U V : Panel} (x : U.west = V.west) (y : U.south = V.south)
        (b : U.width = V.width) (h : U.height = V.height) : U = V := by
      cases U; cases V; congr
    exact ext x y b h
  rwa [same] at hull

theorem unread (m : Nat) (off : -364 < z.1+z.2) :
    Unread band.word T (310*m) (scale band.drift m) z := by
  obtain ⟨walk,_,tr⟩ := evidence hit
  intro j _ k eq
  have u : j%310 < path.length := by rw [walk.1]; exact Nat.mod_lt _ (by decide)
  have h := of_decide_eq_true (List.all_eq_true.mp half _ (List.getElem_mem u))
  rw [walk.2] at h
  have same : (orbit band.word (T+j)).cell =
      shift band.drift (j/310) (orbit band.word (T+j%310)).cell := by
    have a := congrArg Reading.cell (repeat_observe tr (T+j%310) (by omega) (j/310))
    rw [Nat.add_assoc,Nat.mod_add_div] at a
    exact a
  rw [same] at eq
  simp only [shift,scale,band,Prod.ext_iff,Int.mul_neg] at eq h
  omega

theorem repeated (hm : 0 < m) : Translation.Events band.word (scale band.drift m) (310*m) T :=
  ((spectrum hit).lags (Nat.mul_pos (by decide) hm)).mpr ⟨Nat.le_refl _,m,hm,rfl,rfl⟩

/-- Any unread cell of the block must have a blank ray at the entrance.
A nonzero value at just one such site suffices for failure. -/
theorem necessary (hm : 0 < m) (h : Hull band.word (T+i) (310*m) B)
    (off : -364 < z.1+z.2) (mem : B.Inside z) (pass : Works T m i) :
    EmptyRay T m z := by
  have hd := TurmiteInterop.Itinerary.scale_ne (spectrum hit).moves hm
  exact (GapReturn.clear_iff hd (unread hit _ off)).mp
    ((GapReturn.rays (repeated hit hm) (Nat.mul_pos (by decide) hm) hd (by omega) h).mp
      pass z mem)

/-- Check a hole by the difference from two successful departure boxes. -/
theorem comparison {a c : Nat} {U W : Panel}
    (hm : 0 < m) (okU : boxCheck m a U = true) (okB : boxCheck m i B = true)
    (okW : boxCheck m c W = true) (left : Works T m a) (right : Works T m c)
    (D : Cell → Prop) (part : ∀ z, D z → B.Inside z ∧ -364 < z.1+z.2)
    (cover : ∀ z, B.Inside z → U.Inside z ∨ W.Inside z ∨ D z) :
    Works T m i ↔ ∀ z, D z → EmptyRay T m z :=
  GapReturn.uncovered (repeated hit hm) (Nat.mul_pos (by decide) hm)
    (TurmiteInterop.Itinerary.scale_ne (spectrum hit).moves hm)
    (Nat.le_add_right _ _) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    (boxes hit hm okU) (boxes hit hm okB) (boxes hit hm okW) left right D
    (fun z hz => ⟨(part z hz).1,unread hit _ (part z hz).2⟩) cover

theorem direct (hm : 0 < m) (ok : boxCheck m i B = true)
    (off : -364 < z.1+z.2) (mem : B.Inside z) (later : Works T m (i+310*m)) :
    EmptyRay T m z ↔ BlankAt T z := by
  unfold Works at later
  rw [← Nat.add_assoc] at later
  exact GapReturn.direct (repeated hit hm) (Nat.mul_pos (by decide) hm)
    (TurmiteInterop.Itinerary.scale_ne (spectrum hit).moves hm) (Nat.le_add_right _ _)
    (boxes hit hm ok) mem (unread hit _ off) later

end AtlasFrontier.LastFailure.Four
