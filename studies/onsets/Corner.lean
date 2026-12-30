module

public import Corner.Onset

@[expose] public section


/-!
A rectangle must contain the intersection of every occupied row and
column. A persistent phase mismatch at such a site can exclude even
certificates with another lag and drift. See CORNER.md.
-/
namespace AtlasFrontier.Rectangle
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

variable {w : Word} {T q : Nat} {v : Cell} {W : Panel}

/-- The two departures need not be visits to the intersection itself. -/
theorem forced_corner {a b : Nat} {z : Cell} (r : Rectangle w T q v W)
    (ta : T ≤ a) (aq : a < T+q) (tb : T ≤ b) (bq : b < T+q)
    (hx : (orbit w a).cell.1 = z.1) (hy : (orbit w b).cell.2 = z.2) :
    W.Inside z := by
  have x := r.contains_time ta aq
  have y := r.contains_time tb bq
  unfold Panel.Inside at x y ⊢
  rw [hx] at x
  rw [hy] at y
  exact ⟨x.1,x.2.1,y.2.2⟩

variable {B E p : Nat} {d z : Cell} {tight : Panel}

/-- At a common multiple both displacements agree, including at sites
never visited by either copy of the walk. -/
theorem same_displacement (r : Rectangle w T q v W)
    (events : ∀ t, T ≤ t → (orbit w (t+p)).observe = translate d 1 (orbit w t).observe)
    (c : Cell) : shift v p c = shift d q c := by
  have x := iterated_drift (f := fun t => (orbit w t).cell) (T := T) (p := q) (v := v)
    (fun t ht => congrArg Reading.cell (r.readings t ht)) T (Nat.le_refl T) p
  have y := iterated_drift (f := fun t => (orbit w t).cell) (T := T) (p := p) (v := d)
    (fun t ht => congrArg Reading.cell (events t ht)) T (Nat.le_refl T) q
  rw [Nat.mul_comm q] at x
  have eq := x.symm.trans y
  simpa [shift] using eq

/-- Compare at time T + p*q. One route propagates the candidate from T
for p periods. The other starts at T+p and uses q-1 periods of the
known certificate. This requires no coprimality or divisibility. -/
theorem conflict_at_multiple
    (events : ∀ i, B ≤ i → (orbit w (i+p)).observe = translate d 1 (orbit w i).observe)
    (good : Rectangle w E p d tight)
    (bad : (orbit w (B+p)).symbols (shift d 1 z) ≠ (orbit w B).symbols z)
    (inside : tight.Inside (shift d 1 z))
    (lo : B ≤ T) (hi : T ≤ E) (reach : E ≤ T+p)
    (r : Rectangle w T q v W) : ¬ W.Inside z := by
  intro hin
  have eq := r.same_displacement (fun t ht => events t (Nat.le_trans lo ht)) z
  have endpt := (r.propagate_all p 0 (Nat.zero_le q)).field z ⟨_,0,hin,by simp⟩
  rw [Nat.add_zero, Nat.add_zero, Nat.mul_comm q, eq] at endpt
  have pos := r.positive
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q from pos)
  rw [Nat.add_comm] at hk
  let j := T+p-E
  have later := (good.propagate_all k j (by unfold j; omega)).field (shift d 1 z)
    ⟨_,0,inside,by simp⟩
  have atTime : E+(p*k+j) = T+p*q := by rw [hk,Nat.mul_succ]; unfold j; omega
  rw [atTime,show E+j = T+p by unfold j; omega,shift_comp,← hk] at later
  exact conflict_persists events bad lo (later.symm.trans endpt)

/-- For arbitrary drift, exclude a start whenever its period contains
both forcing departures and its first reference period reaches E. -/
theorem corner_bound_of_cover {a b : Nat}
    (events : ∀ S, (∀ t, S ≤ t → (orbit w (t+p)).observe = translate d 1 (orbit w t).observe) ↔ B ≤ S)
    (good : Rectangle w E p d tight)
    (bad : (orbit w (B+p)).symbols (shift d 1 z) ≠ (orbit w B).symbols z)
    (inside : tight.Inside (shift d 1 z))
    (hx : (orbit w a).cell.1 = z.1) (hy : (orbit w b).cell.2 = z.2)
    (reach : E ≤ B+p) (ha : E ≤ a+1) (hb : E ≤ b+1)
    (ca : a < B+q) (cb : b < B+q)
    (r : Rectangle w T q v W) : E ≤ T := by
  have lo := (any_event_iff good.positive events T).mp ⟨q,v,r.positive,r.readings⟩
  by_cases early : T < E
  · have hin := r.forced_corner (by omega) (by omega) (by omega) (by omega) hx hy
    exact False.elim (conflict_at_multiple ((events B).mpr (Nat.le_refl B)) good bad inside
      lo (by omega) (by omega) r hin)
  omega

/-- Project the common displacement on any integral coordinate with
positive reference component u. Then p ≤ q*u. For example d=(2,2)
and p=180 imply q ≥ 90 without a separate least-period argument. -/
theorem projected_lower {u : Nat} (coord : Cell → Int)
    (linear : ∀ v k, coord (shift v k (0,0)) = (k:Int) * coord v)
    (component : coord d = (u:Int)) (pos : 0 < u)
    (events : ∀ t, T ≤ t → (orbit w (t+p)).observe = translate d 1 (orbit w t).observe)
    (r : Rectangle w T q v W) : p ≤ q*u := by
  have eq := congrArg coord (r.same_displacement events (0,0))
  rw [linear,linear,component,← Int.natCast_mul] at eq
  have positive := Nat.mul_pos r.positive pos
  have atLeast : 1 ≤ coord v := by
    by_cases neg : coord v ≤ 0
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) neg
      omega
    omega
  have h := Int.mul_le_mul_of_nonneg_left atLeast (Int.natCast_nonneg p)
  rw [Int.mul_one] at h
  omega

/-- The projected lag bound suffices when both departures fall in
the initial guaranteed part of each possible period. -/
theorem corner_bound_projected {a b u : Nat} (coord : Cell → Int)
    (linear : ∀ v k, coord (shift v k (0,0)) = (k:Int) * coord v)
    (component : coord d = (u:Int)) (pos : 0 < u)
    (events : ∀ S, (∀ t, S ≤ t → (orbit w (t+p)).observe = translate d 1 (orbit w t).observe) ↔ B ≤ S)
    (good : Rectangle w E p d tight)
    (bad : (orbit w (B+p)).symbols (shift d 1 z) ≠ (orbit w B).symbols z)
    (inside : tight.Inside (shift d 1 z))
    (hx : (orbit w a).cell.1 = z.1) (hy : (orbit w b).cell.2 = z.2)
    (ha : E ≤ a+1) (hb : E ≤ b+1)
    (ca : (a+1-B)*u ≤ p) (cb : (b+1-B)*u ≤ p)
    (r : Rectangle w T q v W) : E ≤ T := by
  have lo := (any_event_iff good.positive events T).mp ⟨q,v,r.positive,r.readings⟩
  have bound := r.projected_lower coord linear component pos ((events T).mpr lo)
  have first := Nat.le_of_mul_le_mul_right (Nat.le_trans ca bound) pos
  have second := Nat.le_of_mul_le_mul_right (Nat.le_trans cb bound) pos
  have aux : a+1-B ≤ p := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) ca
  exact corner_bound_of_cover events good bad inside hx hy (by omega) ha hb
    (by omega) (by omega) r

/-- A reference translation with east component one has no shorter
translating lag. Compare integral displacements after p*q steps. -/
theorem unit_lower (one : d.1 = 1)
    (events : ∀ t, T ≤ t → (orbit w (t+p)).observe = translate d 1 (orbit w t).observe)
    (r : Rectangle w T q v W) : p ≤ q := by
  simpa using r.projected_lower (u := 1) Prod.fst (by simp [shift]) one
    (by decide) events

/-- A single conflicting pair excludes every earlier certificate for
unit northeast drift, including larger panels and different periods. -/
theorem corner_bound {w : Word} {B E p a b : Nat} {z : Cell} {tight : Panel}
    (events : ∀ S, (∀ t, S ≤ t → (orbit w (t+p)).observe = translate (1,1) 1 (orbit w t).observe) ↔ B ≤ S)
    (good : Rectangle w E p (1,1) tight)
    (bad : (orbit w (B+p)).symbols (shift (1,1) 1 z) ≠ (orbit w B).symbols z)
    (inside : tight.Inside (shift (1,1) 1 z))
    (hx : (orbit w a).cell.1 = z.1) (hy : (orbit w b).cell.2 = z.2)
    (last : a+1 = E) (later : E ≤ b+1) (covered : b < B+p)
    {T q : Nat} {v : Cell} {W : Panel} (r : Rectangle w T q v W) : E ≤ T := by
  exact corner_bound_projected (u := 1) Prod.fst (by simp [shift]) rfl (by decide)
    events good bad inside hx hy (by omega) later (by omega) (by omega) r

end AtlasFrontier.Rectangle
