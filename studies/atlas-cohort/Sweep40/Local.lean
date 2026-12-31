import Sweep40.Check
import Switch16.Column

/-! Check one loss. All uses of the read at E below are specific to a
checked entry. The general theorem in CornerRay depends on the reached set. -/
namespace AtlasFrontier.SwitchGuard.Loss40
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteInterop.Itinerary.Corner Events
set_option autoImplicit false
attribute [local irreducible] walk

def Clear (r : Loss) :=
  ∀ y, OnRay r.east r.north r.site r.landing (A r) y → ¬ Reached word (r.time-1) y

structure Evidence (r : Loss) : Prop where
  history : r.Holds word 41943040
  shape : Shape r
  approach : Approach r blank (r.time-14)
  ray : Clear r ↔ pair r = true
  once : pair r = true → rank (pos word blank) (A r) (r.time-1) = 1

theorem verified {a : Snapshot} {t n : Nat} {r : Loss}
    (first : Extreme r.east r.north (Reached word 41943040) r.site ∧
      rank (pos word blank) r.site 41943040 = r.count)
    (before : walk word blank t = decode thin a)
    (ok : test r a n = true)
    (when : t+n+14 = r.time) (after : 41943040 < r.time) : Evidence r := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨shape,reads⟩,loss⟩,sideTest⟩ := ok
  have hist := Loss.sound Landing.first_three first before loss (by omega) after
  have app := read_sound before reads
  have atA := app.2.2.1
  have seen : Reached word (r.time-1) (A r) := ⟨_,by omega,atA⟩
  have extreme := (hist.2.2.2.1 (r.time-1) (by omega)).mpr (by omega)
  have sideOK (p : pair r = true) :
      Extreme r.east r.north (Reached word (r.time-1)) (A r) ∧
      rank (pos word blank) (A r) (r.time-1) = 1 := by
    have b : (other r).test thin word a (n+13) = true := by simpa [p] using sideTest
    obtain ⟨e,k,_⟩ := Loss.witness Landing.first_three before b
      (by change _ = r.time; omega)
    rw [show r.time-1 = t+(n+13) by omega]
    exact ⟨e,k⟩
  refine ⟨hist,shape,by rw [show r.time-14 = t+n by omega]; exact app,?_,fun p => (sideOK p).2⟩
  constructor
  · intro clear
    cases q : pair r with
    | true => rfl
    | false =>
      have onF := app.2.2.2.2.2.2.2.2 q
      have bound : 0 < lag r := Nat.pos_of_ne_zero (by simpa [pair] using q)
      exact False.elim (clear (F r) shape.2.2.2.1 ⟨_,by omega,onF⟩)
  · exact fun p => (shape.2.2.1.clear extreme seen).mp (sideOK p).1

private theorem mono (z : Cell) {i j : Nat} (le : i ≤ j) :
    rank (pos word blank) z i ≤ rank (pos word blank) z j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; split <;> omega

/-- The second loss is always of a recent addition. Over the whole
history of the walk up to the landing it has only one visit. -/
theorem Evidence.fresh {r : Loss} (h : Evidence r) (p : pair r = true)
    (i : Nat) (hi : i < r.time) : pos word blank i = A r ↔ i = r.time-3 := by
  have late := h.history.1
  have eq := h.approach.2.2.1
  rw [show r.time-14+11 = r.time-3 by omega] at eq
  refine ⟨fun hit => ?_,fun e => e.symm ▸ eq⟩
  have bound := h.once p
  have inc {j : Nat} (hit : pos word blank j = A r) :
      rank (pos word blank) (A r) (j+1) = rank (pos word blank) (A r) j + 1 := by
    rw [rank,ite_eq_left hit.symm]
  have a := inc hit
  have b := inc eq
  by_cases last : i = r.time-1
  · rw [last,h.history.2.1,h.shape.1] at hit
    exact False.elim (h.shape.2.2.1.corners.1 hit)
  by_cases before : i < r.time-3
  · have := mono (A r) (show i+1 ≤ r.time-3 by omega)
    have := mono (A r) (show r.time-3+1 ≤ r.time-1 by omega)
    omega
  by_cases after : r.time-3 < i
  · have := mono (A r) (show r.time-3+1 ≤ i by omega)
    have := mono (A r) (show i+1 ≤ r.time-1 by omega)
    omega
  omega

theorem Evidence.classify {r : Loss} (h : Evidence r) (u v : Bool) (z : Cell) :
    (Extreme u v (Reached word (r.time-1)) z ∧ ¬ Extreme u v (Reached word r.time) z) ↔
      u = r.east ∧ v = r.north ∧ (z = r.site ∨ z = A r ∧ pair r = true) := by
  have late := h.history.1
  have e := (h.history.2.2.2.1 (r.time-1) (by omega)).mpr (by omega)
  have a := h.approach.2.2.1
  have b : Reached word (r.time-1) (A r) := ⟨_,by omega,a⟩
  have eq : r.time-1+1 = r.time := by omega
  have land := h.history.2.2.1
  have d : pos word blank (r.time-1+1) = r.landing := eq.symm ▸ land
  have all := h.shape.2.2.1.losses e b d
  have loss := (all _).mpr (Or.inl rfl) |>.2
  rw [eq] at all
  have localLoss := all z
  change _ ↔ _ ∨ _ ∧ Clear r at localLoss
  rw [h.ray] at localLoss
  constructor
  · rintro ⟨x,y⟩
    obtain ⟨rfl,rfl⟩ := e.unique_order loss (by omega) x (by rw [eq]; exact y)
    exact ⟨rfl,rfl,localLoss.mp ⟨x,y⟩⟩
  · rintro ⟨rfl,rfl,k⟩
    exact localLoss.mpr k

theorem Evidence.predict {r : Loss} (h : Evidence r) :
    (Extreme r.east r.north (Reached word (r.time-1)) (A r) ∧
      ¬ Extreme r.east r.north (Reached word r.time) (A r)) ↔
    old word blank (r.time-4) = 0 := by
  have late := h.history.1
  have ne := h.shape.2.2.1.corners.1.symm
  have read := h.approach.2.1
  rw [show r.time-14+10 = r.time-4 by omega] at read
  rw [h.classify,read]
  cases p : pair r <;> simp [ne]

end AtlasFrontier.SwitchGuard.Loss40
