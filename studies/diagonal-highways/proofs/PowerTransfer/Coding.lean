module

public import PowerTransfer.Infinite
@[expose] public section

/-!
A binary sequence written as phase-3 marks on a single diagonal is observable
at the period-18 block starts. The correspondence also goes the other way.
Last visits show that each tail agreement of the sequence suffices, even at
the specified time cut. No finiteness hypothesis is made.
-/
set_option autoImplicit false
namespace PowerTransfer.Eighteen
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Memory
open TurmiteLean.Highways.Short

/-- Along coincident paths the initial offsets persist, including on revisits. -/
private theorem offset {w : Word} {s : State} (ok : Valid w s) (path : pos w s = pos w blank)
    (t : Nat) (z : Cell) :
    ink w s t z = (ink w blank t z + s.symbols z) % w.turns.length := by
  induction t with
  | zero =>
    change s.symbols z = (0 + s.symbols z) % _
    rw [Nat.zero_add, Nat.mod_eq_of_lt (ok z)]
  | succ t ih =>
    rw [next_ink, next_ink, path]
    split
    next hit =>
      change (ink w s t (pos w s t) + 1) % _ =
        ((ink w blank t (pos w blank t) + 1) % _ + _) % _
      rw [path, ← hit, ih, Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
    next => exact ih

private theorem shift_site (q d : Nat) :
    shift (southwest d) (site q) = site (q+d) := by
  apply Prod.ext <;> simp [shift, southwest, site] <;> omega

variable {k : Nat} {hk : 0 < k} {S : Nat → Prop}

private theorem same_path_diag (hk2 : 2 ≤ k) (S : Nat → Prop) :
    pos (rule k hk) (diagonal S) = pos (rule k hk) blank := by
  rw [path_eq (diagonal_valid hk2 S) (diagonal_compatible S), same_path]

private theorem blank_pair (hk2 : 2 ≤ k) (t d : Nat) (ht : 55 ≤ t) :
    dir (rule k hk) blank (t+18*d) = dir (rule k hk) blank t ∧
    old (rule k hk) blank (t+18*d) = old (rule k hk) blank t := by
  have base := (traceFrom_iff (valid_blank _) _ _ _).mp (blank_trace (hk := hk) hk2)
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    have step := base (t+18*d) (by omega)
    exact ⟨step.1.trans ih.1, step.2.1.trans ih.2⟩

/-- Every visit to diagonal site q has occurred by its block-start time. -/
private theorem visit_bound (hk2 : 2 ≤ k) {t q : Nat}
    (hit' : pos (rule k hk) blank t = site q) : t ≤ 55+18*q := by
  exact Nat.le_of_not_gt (fun late => last_visit hk2 q t late hit')

private theorem aligned_marks (hk2 : 2 ≤ k) {A d : Nat} (hA : 55 ≤ A)
    (seq : ∀ q, A ≤ 55+18*q → (S q ↔ S (q+d))) (t : Nat) (ht : A ≤ t) :
    (diagonal S).symbols (pos (rule k hk) blank (t+18*d)) =
    (diagonal S).symbols (pos (rule k hk) blank t) := by
  have tr := blocks_translate (valid_blank (rule k hk))
    (show Compatible blank from ⟨rfl,rfl,fun _ => rfl⟩) d t (by omega)
  have iff_marks :
      (∃ j, S j ∧ pos (rule k hk) blank (t+18*d) = site j) ↔
      (∃ q, S q ∧ pos (rule k hk) blank t = site q) := by
    constructor
    · rintro ⟨j,sj,ej⟩
      have bound := visit_bound hk2 ej
      obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ j by omega)
      refine ⟨q,(seq q (by omega)).mpr sj,?_⟩
      exact shift_injective (southwest d) (tr.symm.trans (ej.trans (shift_site q d).symm))
    · rintro ⟨q,sq,eq⟩
      have bound := visit_bound hk2 eq
      exact ⟨q+d,(seq q (by omega)).mp sq,tr.trans
        ((congrArg (shift (southwest d)) eq).trans (shift_site q d))⟩
  simp only [diagonal]
  split
  next h => exact (ite_eq_left (iff_marks.mp h)).symm
  next h => exact (ite_eq_right (fun h' => h (iff_marks.mpr h'))).symm

/-- The cut A is a time, not a block index. At A ≥ 55 the mark comparisons
whose last visits are at or after A give an exact test for the stated lag. -/
theorem diagonal_cut_iff (hk2 : 2 ≤ k) (S : Nat → Prop) (A d : Nat) (hA : 55 ≤ A) :
    traceFrom (rule k hk) (diagonal S) A (18*d) (southwest d) ↔
      ∀ q, A ≤ 55+18*q → (S q ↔ S (q+d)) := by
  have ok := diagonal_valid (hk := hk) hk2 S
  have path := same_path_diag (hk := hk) hk2 S
  have headings (t : Nat) : dir (rule k hk) (diagonal S) t = dir (rule k hk) blank t :=
    (project_walk ok (diagonal_compatible S) t).heading.trans (projected root k hk t).heading.symm
  rw [traceFrom_iff ok]
  constructor
  · intro tail q hq
    have reads : machineRead (rule k hk) (diagonal S) (55+18*(q+d)) =
        machineRead (rule k hk) (diagonal S) (55+18*q) := by
      rw [machineRead_eq ok, machineRead_eq ok, Nat.mul_add, ← Nat.add_assoc]
      exact (tail _ hq).2.1
    have base : machineRead (rule k hk) blank (55+18*(q+d)) =
        machineRead (rule k hk) blank (55+18*q) := by
      rw [machineRead_eq (valid_blank _), machineRead_eq (valid_blank _),
          Nat.mul_add, ← Nat.add_assoc]
      exact (blank_pair hk2 (55+18*q) d (by omega)).2
    have a := diagonal_reads (hk := hk) hk2 S (q+d)
    rw [reads, base, diagonal_reads hk2 S q] at a
    exact ⟨fun h => Classical.byContradiction fun hn => (a.mpr hn) h,
      fun h => Classical.byContradiction fun hn => (a.mp hn) h⟩
  · intro seq t ht
    have base := blank_pair (hk := hk) hk2 t d (by omega)
    refine ⟨(headings _).trans (base.1.trans (headings t).symm), ?_,
      blocks_translate ok (diagonal_compatible S) d t (by omega)⟩
    have read (u : Nat) : old (rule k hk) (diagonal S) u =
        (old (rule k hk) blank u + (diagonal S).symbols (pos (rule k hk) blank u)) %
          (rule k hk).turns.length := by
      change ink _ _ _ (pos _ _ _) = _
      rw [path]
      exact offset ok path u _
    rw [read, read t, base.2, aligned_marks (hk := hk) hk2 hA seq t ht]

/-- The complete positive-lag spectrum for arbitrary binary decoration. -/
theorem diagonal_spectrum (hk2 : 2 ≤ k) (S : Nat → Prop) {p : Nat} (hp : 0 < p) (v : Cell) :
    observed (rule k hk) (diagonal S) p v ↔
      ∃ d : Nat, 0 < d ∧ p = 18*d ∧ v = southwest d ∧
        ∃ Q : Nat, ∀ q, Q ≤ q → (S q ↔ S (q+d)) := by
  rw [observed_iff_from]
  constructor
  · rintro ⟨A,tr⟩
    have ok := diagonal_valid (hk := hk) hk2 S
    have path := (traceFrom_iff ok _ _ _).mp tr
    obtain ⟨d,rfl,rfl⟩ := (position_spectrum ok (diagonal_compatible S) p v).mp
      ⟨A,fun t ht => (path t ht).2.2⟩
    have late : traceFrom (rule k hk) (diagonal S) (max 55 A) (18*d) (southwest d) :=
      fun t ht => tr t (by omega)
    have bits := (diagonal_cut_iff hk2 S _ _ (by omega)).mp late
    exact ⟨d,by omega,rfl,rfl,A,fun q hq => bits q (by omega)⟩
  · rintro ⟨d,_,rfl,rfl,Q,h⟩
    exact ⟨55+18*Q, (diagonal_cut_iff hk2 S _ _ (by omega)).mpr
      (fun q hq => h q (by omega))⟩

/-- A diagonal mark every m sites realizes any desired multiple of 18 as
the *least* observed translating lag, with the original geometric path. -/
theorem every_multiple (hk2 : 2 ≤ k) (m : Nat) (hm : 0 < m) :
    TurmiteInterop.LeastLag (lags (rule k hk) (diagonal (fun q => m ∣ q))) (18*m) := by
  have positive : 0 < 18*m := Nat.mul_pos (by decide) hm
  constructor
  · refine ⟨positive,TurmiteInterop.point (southwest m),⟨0,?_⟩,?_⟩
    · change -(m : Int) ≠ 0
      omega
    · apply (diagonal_spectrum (hk := hk) hk2 _ positive (southwest m)).mpr
      refine ⟨m,hm,rfl,rfl,0,fun q _ => ?_⟩
      rw [Nat.add_comm q m]
      exact Nat.dvd_add_iff_right (Nat.dvd_refl m)
  · rintro p ⟨hp,u,_,tr⟩
    have obs : observed (rule k hk) (diagonal (fun q => m ∣ q)) p (TurmiteInterop.pair u) := by
      unfold observed
      rw [TurmiteInterop.point_pair]
      exact tr
    obtain ⟨d,hd,rfl,_,Q,h⟩ := (diagonal_spectrum hk2 _ hp _).mp obs
    have dv : m ∣ m*Q := Nat.dvd_mul_right _ _
    have multiple := (h (m*Q) (Nat.le_mul_of_pos_left Q hm)).mp dv
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hd ((Nat.dvd_add_iff_right dv).mpr multiple))

end PowerTransfer.Eighteen
