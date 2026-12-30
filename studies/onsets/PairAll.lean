module

public import Corner.Turns
public import Pair259
public import Corner.Restrict
public import Corner

@[expose] public section


/-! The first simultaneous certificate and the cost of maintaining
a shared rectangle when the two velocities differ. See PAIR-ALL.md. -/
namespace AtlasFrontier.Pair
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open AtlasFrontier.Verified
set_option autoImplicit false
set_option maxHeartbeats 6400000

/-- Each row can choose its own lag, direction and, when relevant, panel.
The second time is shared by the pose and the turn sequence. -/
def Times (w : Word) (x y b e : Nat) : Prop :=
  ∀ T : Nat,
    ((∃ p v, 0 < p ∧ ∀ t, T ≤ t →
        (orbit w (t+p)).cell = shift v 1 (orbit w t).cell) ↔ x ≤ T) ∧
    ((∃ p v, 0 < p ∧ ∀ t, T ≤ t →
        (orbit w (t+p)).cell = shift v 1 (orbit w t).cell ∧
        (orbit w (t+p)).heading = (orbit w t).heading) ↔ y ≤ T) ∧
    ((∃ p, 0 < p ∧ ∀ t, T ≤ t → relativeTurn w (t+p) = relativeTurn w t) ↔ y ≤ T) ∧
    ((∃ p v, 0 < p ∧ ∀ t, T ≤ t →
        (orbit w (t+p)).observe = translate v 1 (orbit w t).observe) ↔ b ≤ T) ∧
    ((∃ p v W, Rectangle w T p v W) ↔ e ≤ T)

theorem short_times : Times short 194 195 205 259 := by
  intro T
  have pos := common.1.positive
  refine ⟨any_position_iff pos LLLLLLRRRRR.positions_iff T,
    any_pose_iff pos LLLLLLRRRRR.poses_iff T,
    any_turn_iff pos LLLLLLRRRRR.turns_iff T,
    any_event_iff pos LLLLLLRRRRR.events_iff T,?_,
    fun h => ⟨78,(1,1),(LLLLLLRRRRR.rectangles_iff T).mpr h⟩⟩
  rintro ⟨_,_,_,r⟩
  exact LLLLLLRRRRR.any_rectangle r

theorem long_times : Times long 190 191 209 259 := by
  intro T
  have pos := common.2.positive
  refine ⟨any_position_iff pos LLLLLLRLRLR.positions_iff T,
    any_pose_iff pos LLLLLLRLRLR.poses_iff T,
    any_turn_iff pos LLLLLLRLRLR.turns_iff T,
    any_event_iff pos LLLLLLRLRLR.events_iff T,?_,
    fun h => ⟨82,(1,1),(LLLLLLRLRLR.rectangles_iff T).mpr h⟩⟩
  rintro ⟨_,_,_,r⟩
  exact LLLLLLRLRLR.any_rectangle r

/-- Both rows have literal blank starts. The shared rectangle is
quantified outside the independent choices of lags and drift vectors. -/
theorem pair_times :
    Times short 194 195 205 259 ∧ Times long 190 191 209 259 ∧
    (∀ T, (∃ W, Shared T W) ↔ 259 ≤ T) :=
  ⟨short_times,long_times,shared_iff⟩

/-- The complete sets of positive turn periods at any chosen start. -/
theorem turn_lags (T q : Nat) (pos : 0 < q) :
    ((∀ t, T ≤ t → relativeTurn short (t+q) = relativeTurn short t) ↔ 195 ≤ T ∧ 78 ∣ q) ∧
    ((∀ t, T ≤ t → relativeTurn long (t+q) = relativeTurn long t) ↔ 191 ≤ T ∧ 82 ∣ q) :=
  ⟨TurnGeometry.turn_periods (d := (1,1)) rfl
    ((LLLLLLRRRRR.positions_iff 194).mpr (by decide)) LLLLLLRRRRR.turns_iff pos,
   TurnGeometry.turn_periods (d := (1,1)) rfl
    ((LLLLLLRLRLR.positions_iff 190).mpr (by decide)) LLLLLLRLRLR.turns_iff pos⟩

/-- Exactly three disagreements in the initial box. The corner proof
uses only the last one. -/
def conflicts (W : Panel) (a b : Cell → Nat) : List Cell :=
  W.cells.filter fun z => decide (a z ≠ b (shift (1,1) 1 z))

set_option maxHeartbeats 32000000 in
theorem three_conflicts :
    conflicts LLLLLLRRRRR.band.frame (orbit short 205).symbols (orbit short 283).symbols =
      [(1,-2),(2,-2),(1,-1)] ∧
    conflicts LLLLLLRLRLR.band.frame (orbit long 209).symbols (orbit long 291).symbols =
      [(1,-2),(2,-2),(1,-1)] := by
  constructor
  · unfold short
    rw [(Comparison.state_at LLLLLLRRRRR.seg205).2.2,(Comparison.state_at LLLLLLRRRRR.seg283).2.2]
    decide +kernel
  · unfold long
    rw [(Comparison.state_at LLLLLLRLRLR.seg209).2.2,(Comparison.state_at LLLLLLRLRLR.seg291).2.2]
    decide +kernel

def slide (W : Panel) (k : Nat) : Panel :=
  ⟨W.west+k,W.south+k,W.width,W.height⟩

/-- A panel adapted to the time, with its southwest corner k steps
along the diagonal, and m extra rows and columns. -/
def box (k m : Nat) := slide (Rectangle.grow tight m) k

/-- Only the last visits to a low edge and the first visits to a high
edge matter. The last two conjuncts in each profile witness sharpness. -/
abbrev Fast (i : Nat) (c : Cell) : Prop :=
  (24 < i → -1 < c.2) ∧ (i < 50 → c.1 < 5) ∧ (i < 55 → c.2 < 5) ∧
  (i = 50 → c.1 = 5) ∧ (i = 55 → c.2 = 5)

abbrev Slow (i : Nat) (c : Cell) : Prop :=
  (32 < i → -1 < c.2) ∧ (i < 58 → c.1 < 5) ∧ (i < 67 → c.2 < 5) ∧
  (i = 81 → c.1 = 2) ∧ (i = 32 → c.2 = -1)

private theorem profile {b : Zone} {a z : Packed} {n : Nat}
    (P : Nat → Cell → Prop) [∀ i c, Decidable (P i c)]
    (hit : b.Entry a (orbit b.word 259)) (ok : b.replay n a = some z)
    (test : ((departures b n a).zipIdx.all fun s => decide (P s.2 s.1)) = true)
    (i : Nat) (hi : i < n) : P i (orbit b.word (259+i)).cell := by
  rw [departures_eq hit ok] at test
  have elem := List.all_eq_true.mp test _ (List.getElem_mem (n := i) (by simp [hi]))
  simpa [run_orbit] using elem

set_option maxHeartbeats 32000000 in
theorem fast_edges : ∀ i, i < 78 → Fast i (orbit short (259+i)).cell :=
  profile (b := LLLLLLRRRRR.At259.band) (z := LLLLLLRRRRR.At259.last) Fast LLLLLLRRRRR.At259.entry
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 32000000 in
theorem slow_edges : ∀ i, i < 82 → Slow i (orbit long (259+i)).cell :=
  profile (b := LLLLLLRLRLR.At259.band) (z := LLLLLLRLRLR.At259.last) Slow LLLLLLRLRLR.At259.entry
    (by decide +kernel) (by decide +kernel)

/-- The smallest box of both departure sets, stored as origin and sizes. -/
def hull (t : Nat) : Panel :=
  ⟨2 + ((t/82 : Nat) : Int),-1 + (((t+49)/82 : Nat) : Int),
    4 + (t+27)/78 - t/82, 7 + (t+22)/78 - (t+49)/82⟩

theorem contains_fast (t j : Nat) (hj : j < 78) :
    (hull t).Inside (orbit short (259+t+j)).cell := by
  let n := (t+j)/78
  let i := (t+j)%78
  have decomp : 259+t+j = 259+(78*n+i) := by unfold n i; omega
  have hi : i < 78 := by unfold i; omega
  have h := fast_edges i hi
  have a := common.1.inside i hi
  rw [decomp,(common.1.propagate_all n i (by omega)).cell]
  simp only [Fast,Panel.Inside,tight,hull,shift,Int.mul_one] at h a ⊢
  omega

theorem contains_slow (t j : Nat) (hj : j < 82) :
    (hull t).Inside (orbit long (259+t+j)).cell := by
  let n := (t+j)/82
  let i := (t+j)%82
  have decomp : 259+t+j = 259+(82*n+i) := by unfold n i; omega
  have hi : i < 82 := by unfold i; omega
  have h := slow_edges i hi
  have a := common.2.inside i hi
  rw [decomp,(common.2.propagate_all n i (by omega)).cell]
  simp only [Slow,Panel.Inside,tight,hull,shift,Int.mul_one] at h a ⊢
  omega

/-- The first start requires the low edges, the last the high edges.
Sharp even if the two lags and drifts are chosen anew at every start. -/
theorem extrema {t : Nat} {W : Panel} (h : Shared (259+t) W) :
    W.west ≤ 2 + ((t/82 : Nat) : Int) ∧
    W.south ≤ -1 + (((t+49)/82 : Nat) : Int) ∧
    5 + (((t+27)/78 : Nat) : Int) < W.west + W.width ∧
    5 + (((t+22)/78 : Nat) : Int) < W.south + W.height := by
  obtain ⟨⟨p,v,r⟩,⟨q,d,s⟩⟩ := h
  have hp : 78 ≤ p := r.unit_lower rfl (fun i hi => common.1.readings i (by omega))
  have hq : 82 ≤ q := s.unit_lower rfl (fun i hi => common.2.readings i (by omega))
  have west := (s.contains_time (i := 259+(82*(t/82)+81)) (by omega) (by omega)).1
  have south := (s.contains_time (i := 259+(82*((t+49)/82)+32)) (by omega) (by omega)).2.2.1
  have east := (r.contains_time (i := 259+(78*((t+27)/78)+50)) (by omega) (by omega)).2.1
  have north := (r.contains_time (i := 259+(78*((t+22)/78)+55)) (by omega) (by omega)).2.2.2
  rw [(common.2.propagate_all _ 81 (by decide)).cell] at west
  rw [(common.2.propagate_all _ 32 (by decide)).cell] at south
  rw [(common.1.propagate_all _ 50 (by decide)).cell] at east
  rw [(common.1.propagate_all _ 55 (by decide)).cell] at north
  simpa [shift,(slow_edges 81 (by decide)).2.2.2.1 rfl,(slow_edges 32 (by decide)).2.2.2.2 rfl,
    (fast_edges 50 (by decide)).2.2.2.1 rfl,(fast_edges 55 (by decide)).2.2.2.2 rfl]
    using And.intro west (And.intro south (And.intro east north))

/-- A single fixed panel for the closed interval of starts [259+a,259+b]. -/
def span (a b : Nat) : Panel :=
  ⟨2 + ((a/82 : Nat) : Int),-1 + (((a+49)/82 : Nat) : Int),
    4 + (b+27)/78 - a/82, 7 + (b+22)/78 - (a+49)/82⟩

theorem exact_interval (a b : Nat) (hab : a ≤ b) :
    (∀ t, a ≤ t → t ≤ b → Both (259+t) (span a b)) ∧
    ∀ W, Shared (259+a) W → Shared (259+b) W →
      (∀ z, (span a b).Inside z → W.Inside z) ∧
      (span a b).width ≤ W.width ∧ (span a b).height ≤ W.height ∧
      (span a b).width*(span a b).height ≤ W.width*W.height := by
  constructor
  · intro t lo hi
    have sub (z) (h : (span a b).Inside z) : (Rectangle.grow tight b).Inside z := by
      simp [Panel.Inside,Rectangle.grow,tight,span] at h ⊢
      omega
    have inner (z) (h : (hull t).Inside z) : (span a b).Inside z := by
      simp [hull,span,Panel.Inside] at h ⊢
      omega
    have fitBoth := shared_interval b (259+t) (by omega) (by omega)
    exact ⟨fitBoth.1.crop sub (fun j hj => inner _ (contains_fast t j hj)),
      fitBoth.2.crop sub (fun j hj => inner _ (contains_slow t j hj))⟩
  · intro W first last
    have l := extrema first
    have u := extrema last
    have hw : (span a b).width ≤ W.width := by simp [span]; omega
    have hh : (span a b).height ≤ W.height := by simp [span]; omega
    refine ⟨?_,hw,hh,Nat.mul_le_mul hw hh⟩
    intro z hz
    simp [Panel.Inside,span] at hz ⊢
    omega

theorem smallest (t : Nat) :
    Both (259+t) (hull t) ∧ ∀ W, Shared (259+t) W →
      (∀ z, (hull t).Inside z → W.Inside z) ∧
      (hull t).width ≤ W.width ∧ (hull t).height ≤ W.height ∧
      (hull t).width*(hull t).height ≤ W.width*W.height :=
  let e := exact_interval t t (Nat.le_refl _)
  ⟨e.1 t (Nat.le_refl _) (Nat.le_refl _),fun W h => e.2 W h h⟩

/-- No uniform bound on either dimension, even for moving boxes. -/
theorem diverges (M : Nat) : ∀ t, 1599*M ≤ t → ∀ W, Shared (259+t) W →
    M ≤ W.width ∧ M ≤ W.height := by
  intro t ht W h
  have bounds := extrema h
  omega

/-- At a simultaneous period boundary the two copies have moved
41*n and 39*n cells. Their least shared box spans both. -/
theorem synchronized (n : Nat) :
    Both (259+3198*n) (box (39*n) (2*n)) ∧
    ∀ W, Shared (259+3198*n) W →
      (∀ z, (box (39*n) (2*n)).Inside z → W.Inside z) ∧
      4+2*n ≤ W.width ∧ 7+2*n ≤ W.height ∧
      (4+2*n)*(7+2*n) ≤ W.width*W.height := by
  have eq : hull (3198*n) = box (39*n) (2*n) := by
    simp [hull,box,slide,Rectangle.grow,tight]
    omega
  have h := smallest (3198*n)
  rw [eq] at h
  exact h

/-- 309 is the last start in the initial common rectangle. -/
theorem tight_iff (T : Nat) : Shared T tight ↔ 259 ≤ T ∧ T ≤ 309 := by
  constructor
  · intro h
    have lo := (shared_iff T).mp ⟨_,h⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
    have e := (extrema h).2.2.1
    simp [tight] at e
    omega
  · rintro ⟨lo,hi⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact ((exact_interval 0 50 (by decide)).1 t (by omega) (by omega)).shared

end AtlasFrontier.Pair
