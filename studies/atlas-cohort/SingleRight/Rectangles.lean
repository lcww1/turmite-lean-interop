import SingleRight.Lags
import Corner.Region

/-! A full certificate exists at every later start and every permitted lag.
At the earliest start its smallest panel is explicit for each multiple. -/
namespace AtlasFrontier.SingleRight
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
attribute [local irreducible] orbit

def southwest (z : Cell) : Prop := z.1 ≤ 2 ∧ z.2 ≤ -2

def panel (n : Nat) : Panel :=
  ⟨-2-2*(n:Int),-5-2*(n:Int),5+2*n,4+2*n⟩

theorem region (u : Nat) :
    Rectangle.Region (rule (u+3)) (entry (u+3)) delta box southwest := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    simp [box,Panel.Inside,southwest] at hz ⊢
    omega
  · intro z hz n
    simp [shift,delta,southwest] at hz ⊢
    omega
  · intro z hz off
    simp [box,shift,delta,southwest,Panel.Inside] at hz off ⊢
    omega
  · intro z hz off
    apply exterior
    simp [box,prefixBox,southwest,Panel.Inside] at hz off ⊢
    omega

theorem cover (u : Nat) {T m : Nat} {W : Panel} (lo : entry (u+3) ≤ T) (hm : 0 < m)
    (sub : ∀ z, W.Inside z → southwest z)
    (inside : ∀ j, j < period (u+3)*m → W.Inside (track (u+3) (T+j)).cell) :
    Rectangle (rule (u+3)) T (period (u+3)*m) (advance m) W := by
  simpa only [advance,delta,Int.mul_comm] using
    (rectangle u).of_region_cover (region u) lo hm sub inside

private theorem sub (n : Nat) (z : Cell) (h : (panel n).Inside z) : southwest z := by
  simp [southwest,panel,Panel.Inside] at h ⊢
  omega

theorem cover_blocks (u n t : Nat) (lt : t < period (u+3)*(n+1)) :
    (panel n).Inside (track (u+3) (entry (u+3)+t)).cell := by
  let p := period (u+3)
  have hj := Nat.mod_lt t (rectangle u).positive
  have h := Nat.mod_add_div t p
  have hn : t / p ≤ n := by
    by_cases hi : n+1 ≤ t / p
    · have := Nat.mul_le_mul_left p hi
      change t < p*(n+1) at lt
      omega
    omega
  have e := ((rectangle u).propagate_all (t/p) (t%p) (Nat.le_of_lt hj)).cell
  rw [Nat.add_comm (period (u+3) * _),h] at e
  rw [e]
  have a := box_covers u (t%p) hj
  unfold p at hn
  unfold p at a ⊢
  generalize t / period (u+3) = b at hn ⊢
  simp [panel,Panel.Inside,shift,box,delta,track] at a ⊢
  omega

/-- In particular, the actual departure hull works at every later
start. It suffices that both upper edges are attained by departures.
No assumption about the lower edges is necessary. -/
theorem tight_cover (u : Nat) {T m : Nat} {W : Panel} (lo : entry (u+3) ≤ T) (hm : 0 < m)
    (inside : ∀ j, j < period (u+3)*m → W.Inside (track (u+3) (T+j)).cell)
    (east : ∃ j < period (u+3)*m, (track (u+3) (T+j)).cell.1 + 1 = W.west + W.width)
    (north : ∃ j < period (u+3)*m, (track (u+3) (T+j)).cell.2 + 1 = W.south + W.height) :
    Rectangle (rule (u+3)) T (period (u+3)*m) (advance m) W := by
  have active (j : Nat) : southwest (track (u+3) (T+j)).cell := by
    rw [show T+j = entry (u+3)+(T+j-entry (u+3)) by omega]
    have h := Nat.le_mul_of_pos_left (T+j+1) (rectangle u).positive
    exact sub (T+j) _ (cover_blocks u (T+j) _ (by omega))
  refine cover u lo hm ?_ inside
  intro z hz
  obtain ⟨a,_,ha⟩ := east
  obtain ⟨b,_,hb⟩ := north
  have := (active a).1
  have := (active b).2
  unfold Panel.Inside at hz
  unfold southwest
  omega

/-- At the first eligible start, add two cells west and south per extra block. -/
theorem at_entry (u n : Nat) :
    Rectangle (rule (u+3)) (entry (u+3)) (period (u+3)*(n+1)) (advance (n+1)) (panel n) :=
  cover u (Nat.le_refl _) (by omega) (sub n) (cover_blocks u n)

theorem rectangle_lags (u T q : Nat) (v : Cell) (pos : 0 < q) :
    (∃ W, Rectangle (rule (u+3)) T q v W) ↔ entry (u+3) ≤ T ∧ Allowed (u+3) q v := by
  constructor
  · rintro ⟨W,r⟩
    exact ⟨any_rectangle u r,((event_lags u T q v pos).mp r.readings).2⟩
  · rintro ⟨lo,n,rfl,rfl⟩
    refine ⟨panel (T+n),cover u lo (by omega) (sub _) ?_⟩
    intro j hj
    have h := Nat.le_mul_of_pos_left T (rectangle u).positive
    rw [show T+j = entry (u+3)+(T+j-entry (u+3)) by omega]
    apply cover_blocks
    rw [Nat.add_assoc,Nat.mul_add]
    omega

private theorem west (u : Nat) :
    (track (u+3) (entry (u+3)+(39+8*u))).cell = (-2,-3) := by
  open Op in
    rw [during (xs := firstHalf ++ [l,l,l,spin ⟨2,0⟩,r,l]) (by decide +kernel)
      (by decide +kernel)]
  simp only [Config.atN,start]
  decide +kernel

/-- The whole panel is forced, even among rectangles with arbitrary origin. -/
theorem contains_panel (u n : Nat) {W : Panel}
    (r : Rectangle (rule (u+3)) (entry (u+3)) (period (u+3)*(n+1)) (advance (n+1)) W)
    (z : Cell) (hz : (panel n).Inside z) : W.Inside z := by
  have first := r.inside 0 r.positive
  change W.Inside (track (u+3) (entry (u+3))).cell at first
  rw [(checkpoints u).1] at first
  have last (i : Nat) (hi : i < period (u+3)) :
      W.Inside (shift delta n (track (u+3) (entry (u+3)+i)).cell) := by
    rw [← ((rectangle u).propagate_all n i (Nat.le_of_lt hi)).cell]
    exact r.inside _ (by rw [Nat.mul_succ]; omega)
  have x := last (39+8*u) (by unfold period; omega)
  have y := last (half (u+3)) (by unfold period half; omega)
  rw [west] at x
  rw [(checkpoints u).2.2] at y
  simp [panel,Panel.Inside,shift,delta] at first x y hz ⊢
  omega

end AtlasFrontier.SingleRight
