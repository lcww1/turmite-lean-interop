module

public import Thirteen.Onsets
public import Corner.Quadrant

@[expose] public section


/-! Exact departure hulls, even when an interval of starts shares a
single fixed panel. All coordinates refer to the unmirrored walk. -/
namespace AtlasFrontier.Verified.LLLLLLRRRRLRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def tight : Panel := ⟨2,-1,5,8⟩

theorem base : Rectangle band.word 291 180 (2,2) tight := At291.certificate

theorem clear : Rectangle.ClearNE band.word 291 tight :=
  Rectangle.clearNE_of_snapshot (r := window) (bits := 4) seg291 (by decide +kernel)

abbrev Edges (i : Nat) (c : Cell) : Prop :=
  ((81 < i → 3 ≤ c.1) ∧ (28 < i → 0 ≤ c.2) ∧ (122 < i → 1 ≤ c.2) ∧
    (i < 54 → c.1 ≤ 4) ∧ (i < 148 → c.1 ≤ 5) ∧
    (i < 59 → c.2 ≤ 4) ∧ (i < 153 → c.2 ≤ 5)) ∧
  (i = 81 → c.1 = 2) ∧ (i = 179 → c.1 = 3) ∧
  (i = 28 → c.2 = -1) ∧ (i = 122 → c.2 = 0) ∧
  (i = 54 → c.1 = 5) ∧ (i = 148 → c.1 = 6) ∧
  (i = 59 → c.2 = 5) ∧ (i = 153 → c.2 = 6)

private theorem profile {b : Zone} {a z : Packed} {n : Nat}
    (P : Nat → Cell → Prop) [∀ i c, Decidable (P i c)]
    (hit : b.Entry a (orbit b.word 291)) (ok : b.replay n a = some z)
    (test : ((departures b n a).zipIdx.all fun s => decide (P s.2 s.1)) = true)
    (i : Nat) (hi : i < n) : P i (orbit b.word (291+i)).cell := by
  rw [departures_eq hit ok] at test
  have elem := List.all_eq_true.mp test _ (List.getElem_mem (n := i) (by simp [hi]))
  simpa [run_orbit] using elem

theorem edge_profile : ∀ i, i < 180 → Edges i (track (291+i)).cell :=
  profile (b := At291.band) (z := At291.last) Edges At291.entry
    (by decide +kernel) (by decide +kernel)

/-- Offsets are relative to 291. Coordinates are inclusive. -/
def west (t : Nat) : Int := 2 + (t/180 : Nat) + ((t+98)/180 : Nat)
def south (t : Nat) : Int := -1 + ((t+151)/180 : Nat) + ((t+57)/180 : Nat)
def east (t n : Nat) : Int := 6 + 2*(n : Int) + ((t+125)/180 : Nat) + ((t+31)/180 : Nat)
def north (t n : Nat) : Int := 6 + 2*(n : Int) + ((t+120)/180 : Nat) + ((t+26)/180 : Nat)

/-- The parameter n counts extra periods after the first. -/
def hull (a b n : Nat) : Panel :=
  ⟨west a,south a,(east b n - west a + 1).toNat,(north b n - south a + 1).toNat⟩

def drift (n : Nat) : Cell := (2*((n:Int)+1),2*((n:Int)+1))

theorem fits (a b n t j : Nat) (lo : a ≤ t) (hi : t ≤ b) (hj : j < 180*(n+1)) :
    (hull a b n).Inside (track (291+t+j)).cell := by
  let k := (t+j)/180
  let i := (t+j)%180
  have decomp : 291+t+j = 291+(180*k+i) := by unfold k i; omega
  have lt : i < 180 := by unfold i; omega
  have h := (edge_profile i lt).1
  have x := base.inside i lt
  unfold track at h ⊢
  rw [decomp,(base.propagate_all k i (by omega)).cell]
  simp only [Panel.Inside,tight,shift,hull] at x ⊢
  refine ⟨?_,?_,?_,?_⟩
  · unfold west; omega
  · unfold east west; omega
  · unfold south; omega
  · unfold north south; omega

theorem valid (a b n t : Nat) (lo : a ≤ t) (hi : t ≤ b) :
    Rectangle band.word (291+t) (180*(n+1)) (drift n) (hull a b n) := by
  have eq : drift n = (((n+1 : Nat) : Int)*2,((n+1 : Nat) : Int)*2) := by
    simp [drift,Int.mul_comm]
  rw [eq]
  refine base.of_cover (by decide) (by decide) clear (by omega) (by omega) ?_ (fun j => fits a b n t j lo hi)
  intro z hz
  simp only [Rectangle.NE,tight]
  have x := hz.1
  have y := hz.2.2.1
  simp only [hull,west,south] at x y
  omega

/-- Only coverage of departures is needed. The two witnesses per
coordinate in each 180-step cycle have unequal gaps. -/
theorem extrema {t n : Nat} {v : Cell} {W : Panel}
    (r : Rectangle band.word (291+t) (180*(n+1)) v W) :
    W.west ≤ west t ∧ W.south ≤ south t ∧
    east t n < W.west + W.width ∧ north t n < W.south + W.height := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold west
    have a := (r.contains_time (i := 291+(180*((t+98)/180)+81)) (by omega) (by omega)).1
    rw [(base.propagate_all _ 81 (by decide)).cell] at a
    have ha := (edge_profile 81 (by decide)).2.1 rfl
    unfold track at ha
    simp only [shift,ha] at a
    have b := (r.contains_time (i := 291+(180*((t+0)/180)+179)) (by omega) (by omega)).1
    rw [(base.propagate_all _ 179 (by decide)).cell] at b
    have hb := (edge_profile 179 (by decide)).2.2.1 rfl
    unfold track at hb
    simp only [shift,hb] at b
    omega
  · unfold south
    have a := (r.contains_time (i := 291+(180*((t+151)/180)+28)) (by omega) (by omega)).2.2.1
    rw [(base.propagate_all _ 28 (by decide)).cell] at a
    have ha := (edge_profile 28 (by decide)).2.2.2.1 rfl
    unfold track at ha
    simp only [shift,ha] at a
    have b := (r.contains_time (i := 291+(180*((t+57)/180)+122)) (by omega) (by omega)).2.2.1
    rw [(base.propagate_all _ 122 (by decide)).cell] at b
    have hb := (edge_profile 122 (by decide)).2.2.2.2.1 rfl
    unfold track at hb
    simp only [shift,hb] at b
    omega
  · unfold east
    have a := (r.contains_time (i := 291+(180*((t+125)/180 + n)+54)) (by omega) (by omega)).2.1
    rw [(base.propagate_all _ 54 (by decide)).cell] at a
    have ha := (edge_profile 54 (by decide)).2.2.2.2.2.1 rfl
    unfold track at ha
    simp only [shift,ha] at a
    have b := (r.contains_time (i := 291+(180*((t+31)/180 + n)+148)) (by omega) (by omega)).2.1
    rw [(base.propagate_all _ 148 (by decide)).cell] at b
    have hb := (edge_profile 148 (by decide)).2.2.2.2.2.2.1 rfl
    unfold track at hb
    simp only [shift,hb] at b
    omega
  · unfold north
    have a := (r.contains_time (i := 291+(180*((t+120)/180 + n)+59)) (by omega) (by omega)).2.2.2
    rw [(base.propagate_all _ 59 (by decide)).cell] at a
    have ha := (edge_profile 59 (by decide)).2.2.2.2.2.2.2.1 rfl
    unfold track at ha
    simp only [shift,ha] at a
    have b := (r.contains_time (i := 291+(180*((t+26)/180 + n)+153)) (by omega) (by omega)).2.2.2
    rw [(base.propagate_all _ 153 (by decide)).cell] at b
    have hb := (edge_profile 153 (by decide)).2.2.2.2.2.2.2.2 rfl
    unfold track at hb
    simp only [shift,hb] at b
    omega

/-- The same panel throughout [291+a,291+b]. Even a competitor using
different lags at the endpoints cannot shrink one of the edges if the lag at the later endpoint
is at least 180*(n+1). -/
theorem exact_interval (a b n : Nat) :
    (∀ t, a ≤ t → t ≤ b → Rectangle band.word (291+t) (180*(n+1)) (drift n) (hull a b n)) ∧
    ∀ {W : Panel} {i j : Nat} {u v : Cell}, n ≤ j →
      Rectangle band.word (291+a) (180*(i+1)) u W → Rectangle band.word (291+b) (180*(j+1)) v W →
      (∀ z, (hull a b n).Inside z → W.Inside z) ∧
      (hull a b n).width ≤ W.width ∧ (hull a b n).height ≤ W.height ∧
      (hull a b n).width*(hull a b n).height ≤ W.width*W.height := by
  refine ⟨valid a b n,?_⟩
  intro W i j u v hj first last
  have hx := (extrema first).1
  have hy := (extrema first).2.1
  have ex : east b n < W.west + W.width := by
    have := (extrema last).2.2.1
    unfold east at *
    omega
  have ey : north b n < W.south + W.height := by
    have := (extrema last).2.2.2
    unfold north at *
    omega
  have hw : (hull a b n).width ≤ W.width := by simp only [hull]; omega
  have hh : (hull a b n).height ≤ W.height := by simp only [hull]; omega
  refine ⟨?_,hw,hh,Nat.mul_le_mul hw hh⟩
  intro z hz
  simp only [hull,Panel.Inside] at hz ⊢
  omega

theorem rectangle_lags (T q : Nat) (v : Cell) :
    (∃ W, Rectangle band.word T q v W) ↔ 291 ≤ T ∧ Allowed q v := by
  constructor
  · rintro ⟨W,r⟩
    exact ⟨any_rectangle r,((event_lags T q v r.positive).mp r.readings).2⟩
  · rintro ⟨ht,n,rfl,rfl⟩
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
    exact ⟨_,valid a a n a (Nat.le_refl _) (Nat.le_refl _)⟩

theorem tight_iff (T : Nat) :
    (∃ q v, Rectangle band.word T q v tight) ↔ 291 ≤ T ∧ T ≤ 345 := by
  constructor
  · rintro ⟨q,v,r⟩
    obtain ⟨ht,n,rfl,_⟩ := (rectangle_lags T q v).mp ⟨_,r⟩
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
    have x := (extrema r).2.2.1
    simp only [tight,east] at x
    omega
  · rintro ⟨lo,hi⟩
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact ⟨180,(2,2),valid 0 54 0 a (by omega) (by omega)⟩

end AtlasFrontier.Verified.LLLLLLRRRRLRL
