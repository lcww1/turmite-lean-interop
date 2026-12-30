import GapBlank.Limit
import GapReturn.FourExterior
import GapReturn.Four

/-! A finite local test for all three late gaps of Four under a history
bound. No successful neighbouring starts or later starts are assumed. -/
namespace AtlasFrontier.LastFailure.Four
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6400000
attribute [local irreducible] orbit

def Distant (T : Nat) : Prop := ∀ z : Cell, 75 ≤ z.1 → z.2 ≤ -443 → BlankAt T z

/-- A path-only sufficient condition for the auxiliary blankness bound. -/
theorem distant {T : Nat} (avoid : ∀ i, i < T →
    (orbit band.word i).cell.1 < 75 ∨ -443 < (orbit band.word i).cell.2) : Distant T := by
  intro z x y
  apply GapBlank.off_blank
  intro i hi eq
  have := avoid i hi
  rw [eq] at this
  omega

def ClearBox (T : Nat) (B : Panel) : Prop :=
  ∀ z, B.Inside z → ¬ Sweep broad band.drift z → BlankAt T z

def Bracketed (T m a b : Nat) : Prop :=
  Works T m (a-1) ∧ Works T m b ∧ Failed T m a b

variable {T i m : Nat} {B : Panel} {z : Cell} (far : Distant T)
include far

private theorem skip (x : -45 ≤ z.1) (y : z.2 ≤ -323) (hm : 40 ≤ m)
    (j : Nat) (pos : 0 < j) : BlankAt T (shift (scale band.drift m) j z) := by
  have lo := Nat.le_mul_of_pos_left m pos
  rw [GapBlank.scaled]
  apply far <;> simp only [shift,band] <;> omega

theorem ray (x : -45 ≤ z.1) (y : z.2 ≤ -323) (hm : 40 ≤ m) :
    EmptyRay T m z ↔ BlankAt T z := by
  constructor
  · intro clear
    simpa [BlankAt] using clear 0
  intro blank j
  cases j with
  | zero => simpa [BlankAt] using blank
  | succ j => exact skip far x y hm _ (by omega)

variable (hit : Arrival T)
include hit

/-- Only the unshifted part of a sufficiently late box needs testing. -/
theorem finite_box (hm : 40 ≤ m) (late : 1240 ≤ i) (ok : boxCheck m i B = true)
    (x : -45 ≤ B.west) (y : B.south + B.height ≤ -322) :
    Works T m i ↔ ClearBox T B := by
  have pos : 0 < m := by omega
  rw [exterior hit pos late (boxes hit pos ok)]
  constructor
  · exact fun h z hz off => h _ ⟨z,0,hz,by simp⟩ off
  rintro clear _ ⟨z,(_|j),hz,rfl⟩ off
  · rw [shift_zero] at off ⊢
    exact clear z hz off
  simp only [Panel.Inside] at hz
  exact skip far (by omega) (by omega) hm _ (by omega)

theorem patch40 :
    Bracketed T 40 4494 4648 ↔
      ClearBox T ⟨-45,-453,126,131⟩ ∧ ClearBox T ⟨-44,-455,127,132⟩ ∧
        ¬ BlankAt T (81,-323) := by
  have l := finite_box far hit (m:=40) (i:=4493) (B:=⟨-45,-453,126,131⟩)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  have r := finite_box far hit (m:=40) (i:=4648) (B:=⟨-44,-455,127,132⟩)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  have mark := ray far (m:=40) (z:=(81,-323)) (by decide) (by decide) (by decide)
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨l.mp a,r.mp b,fun blank => (gap40 hit a b).mp h (mark.mpr blank)⟩
  rintro ⟨a,b,h⟩
  exact ⟨l.mpr a,r.mpr b,obstruction40 hit h⟩

theorem patch41first :
    Bracketed T 41 4804 4960 ↔
      ClearBox T ⟨-42,-459,129,134⟩ ∧ ClearBox T ⟨-41,-461,130,134⟩ ∧
      (¬ BlankAt T (87,-327) ∨ (¬ BlankAt T (87,-326) ∧ ¬ BlankAt T (88,-327))) := by
  have l := finite_box far hit (m:=41) (i:=4803) (B:=⟨-42,-459,129,134⟩)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  have r := finite_box far hit (m:=41) (i:=4960) (B:=⟨-41,-461,130,134⟩)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  have marks (a : Works T 41 4803) (b : Works T 41 4960) := gap41first hit a b
  have u := ray far (m:=41) (z:=(87,-327)) (by decide) (by decide) (by decide)
  have v := ray far (m:=41) (z:=(87,-326)) (by decide) (by decide) (by decide)
  have w := ray far (m:=41) (z:=(88,-327)) (by decide) (by decide) (by decide)
  simp only [u,v,w] at marks
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨l.mp a,r.mp b,(marks a b).mp h⟩
  rintro ⟨a,b,h⟩
  exact ⟨l.mpr a,r.mpr b,(marks (l.mpr a) (r.mpr b)).mpr h⟩

theorem patch41second :
    Bracketed T 41 5232 5268 ↔
      ClearBox T ⟨-38,-464,129,136⟩ ∧ ClearBox T ⟨-38,-464,130,135⟩ ∧
        ¬ BlankAt T (91,-329) := by
  have l := finite_box far hit (m:=41) (i:=5231) (B:=⟨-38,-464,129,136⟩)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  have r := finite_box far hit (m:=41) (i:=5268) (B:=⟨-38,-464,130,135⟩)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  have mark := ray far (m:=41) (z:=(91,-329)) (by decide) (by decide) (by decide)
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨l.mp a,r.mp b,fun blank => (gap41second hit a b).mp h (mark.mpr blank)⟩
  rintro ⟨a,b,h⟩
  exact ⟨l.mpr a,r.mpr b,obstruction41second hit h⟩

end AtlasFrontier.LastFailure.Four
