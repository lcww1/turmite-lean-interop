module

public import Primitive.Cuts
@[expose] public section
set_option autoImplicit false
namespace Primitive.LLR
open TurmiteInterop TurmiteInterop.Itinerary
variable {s : State} {p : Nat} {v : Cell}

abbrev obs (s : State) (p : Nat) (v : Cell) :=
  Observed (machine ant 2) (encode s 2) p (point v)
abbrev lags (s : State) := ObsPeriod (machine ant 2) (encode s 2)

/-- The complete spectrum, for every valid colouring following the blank path. -/
theorem spectrum (ok : Valid ant s) (path : Follows ant blank s) (hp : 0 < p) :
    obs s p v ↔ ∃ d, 0 < d ∧ p = 18*d ∧ v = drift d ∧
      ∃ Q, ∀ q, Q ≤ q → s.symbols (site (q+d)) = s.symbols (site q) := by
  rw [obs, observed_iff (n := 2) rfl ok]
  constructor
  · rintro ⟨A,h⟩
    have tr := h.translates
    unfold Translates at tr
    rw [path.2] at tr
    obtain ⟨d,rfl,rfl⟩ := (positions p v).mp ⟨A,tr⟩
    have bits := ((cut_iff ok path (by omega : 0 < d)).mp h).2
    refine ⟨d,by omega,rfl,rfl,A,fun q hq => ?_⟩
    have eq := bits (q+1) (by omega)
    rwa [show q+1+d = q+d+1 by omega] at eq
  · rintro ⟨d,hd,rfl,rfl,Q,h⟩
    refine ⟨69+18*Q,(cut_iff ok path hd).mpr ⟨by omega,?_⟩⟩
    rintro (_|q) hq
    · omega
    · rw [show q+1+d = q+d+1 by omega]; exact h q (by omega)

theorem position_class (path : Follows ant blank s) :
    LeastLag (PosPeriod ant s) 18 ∧ ∀ A, Translates ant s A 18 (-1,-1) ↔ 38 ≤ A := by
  have tr : ∀ A p v, Translates ant s A p v ↔ Translates ant blank A p v := by
    unfold Translates; rw [path.2]; exact fun _ _ _ => Iff.rfl
  refine ⟨⟨⟨by decide,(-1,-1),by decide,38,(tr ..).mpr ((path_cut 38).mpr (by decide))⟩,?_⟩,
    fun A => (tr ..).trans (path_cut A)⟩
  rintro p ⟨hp,v,_,A,h⟩
  obtain ⟨d,rfl,_⟩ := (positions p v).mp ⟨A,(tr ..).mp h⟩
  omega

open Classical in
noncomputable def marks (S : Nat → Prop) : State :=
  ⟨(0,0),.north,fun z => if ∃ q, S q ∧ z = site q then 1 else 0⟩

theorem legal (S : Nat → Prop) : Valid ant (marks S) := by
  intro z
  simp only [marks,show ant.turns.length = 3 from rfl]
  split <;> decide

theorem follows (S : Nat → Prop) : Follows ant blank (marks S) := by
  refine ⟨rfl,(classify (legal S) rfl rfl).mpr ⟨fun q => ?_,fun t miss => ?_⟩⟩
  · simp only [marks]; split <;> decide
  · simp only [marks]; split
    next h => obtain ⟨q,_,eq⟩ := h; exact absurd eq (miss q)
    next => rfl

open Classical in
theorem bit (S : Nat → Prop) (q : Nat) :
    (marks S).symbols (site q) = if S q then 1 else 0 := by
  have e : ∀ j, site q = site j ↔ q = j := fun j => ⟨site_inj,fun h => h ▸ rfl⟩
  simp [marks,e]

theorem mark_spectrum (S : Nat → Prop) (hp : 0 < p) :
    obs (marks S) p v ↔ ∃ d, 0 < d ∧ p = 18*d ∧ v = drift d ∧
      ∃ Q, ∀ q, Q ≤ q → (S q ↔ S (q+d)) := by
  classical
  have e : ∀ q d, (marks S).symbols (site (q+d)) = (marks S).symbols (site q) ↔
      (S q ↔ S (q+d)) := by
    intro q d
    rw [bit,bit]
    by_cases a : S q <;> by_cases b : S (q+d) <;> simp [a,b]
  rw [spectrum (legal S) (follows S) hp]
  simp only [e]

theorem single_mark (q A : Nat) :
    let s := marks (· = q)
    Painted s ∧ LeastLag (lags s) 18 ∧
      (Repeats ant s A 18 (-1,-1) ↔ 70+18*q ≤ A) := by
  have ok := legal (· = q)
  have path := follows (· = q)
  have paint : Painted (marks (· = q)) := by
    refine ⟨[site q],fun z hz => ?_⟩
    simp only [List.mem_singleton] at hz
    simp [marks,hz]
  refine ⟨paint,?_,?_⟩
  · unfold lags
    rw [← period_sets (n := 2) rfl ok paint]
    exact (position_class path).1
  · change Repeats _ _ _ (18*1) (drift 1) ↔ _
    rw [cut_iff ok path (by decide)]
    constructor
    · rintro ⟨_,h⟩
      apply Classical.byContradiction
      intro early
      have e := h (q+1) (by omega)
      simp [digit,bit] at e
    · intro ha
      refine ⟨by omega,?_⟩
      rintro (_|i) hi
      · omega
      · simp [digit,bit, show i+1 ≠ q by omega, show i ≠ q by omega]

theorem every_multiple (m : Nat) (hm : 0 < m) :
    LeastLag (lags (marks (m ∣ ·))) (18*m) := by
  have hp : 0 < 18*m := by omega
  constructor
  · refine ⟨hp,point (drift m),⟨0,?_⟩,(mark_spectrum _ hp).mpr ⟨m,hm,rfl,rfl,0,?_⟩⟩
    · change -(m : Int) ≠ 0; omega
    · intro q _
      rw [Nat.add_comm]; exact Nat.dvd_add_iff_right (Nat.dvd_refl m)
  · rintro p ⟨hp,u,_,o⟩
    have ob : obs (marks (m ∣ ·)) p (pair u) := by unfold obs; rw [point_pair]; exact o
    obtain ⟨d,hd,rfl,_,Q,h⟩ := (mark_spectrum _ hp).mp ob
    have dv := Nat.dvd_mul_right m Q
    have e := (h (m*Q) (Nat.le_mul_of_pos_left Q hm)).mp dv
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hd ((Nat.dvd_add_iff_right dv).mpr e))

theorem squares : ¬ Steady.Highway (machine ant 2)
    (encode (marks PowerTransfer.Eighteen.isSquare) 2) := by
  rintro ⟨A,p,u,hp,_,o⟩
  have ob : obs (marks PowerTransfer.Eighteen.isSquare) p (pair u) := by
    unfold obs; rw [point_pair]; exact ⟨A,o⟩
  obtain ⟨d,hd,_,_,Q,h⟩ := (mark_spectrum _ hp).mp ob
  exact PowerTransfer.Eighteen.squares_not_periodic Q d hd h


theorem blank_cut (A : Nat) : Repeats ant blank A 18 (-1,-1) ↔ 39 ≤ A := by
  have path : Follows ant blank blank := ⟨rfl,rfl⟩
  change Repeats _ _ _ (18*1) (drift 1) ↔ _
  rw [cut_iff (valid_blank ant) path (by decide)]
  exact ⟨And.left, fun h => ⟨h,fun i _ => by cases i <;> rfl⟩⟩

theorem multiple_cut (m A : Nat) (hm : 0 < m) :
    Repeats ant (marks (m ∣ ·)) A (18*m) (drift m) ↔
      (if m = 1 then 52 else 39) ≤ A := by
  rw [cut_iff (legal _) (follows _) hm]
  have h0 : digit (marks (m ∣ ·)) m = 0 ↔ m ≠ 1 := by
    cases m with
    | zero => omega
    | succ k =>
      by_cases b : k = 0
      · subst k; simp [digit,bit]
      · have ne : ¬ k+1 ∣ k := fun e => by have := Nat.le_of_dvd (by omega) e; omega
        simp [digit,bit,ne,b]
  constructor
  · rintro ⟨h,e⟩
    split
    next isOne =>
      apply Classical.byContradiction
      intro low
      have a := e 0 (by omega)
      rw [Nat.zero_add] at a
      exact (h0.mp a) isOne
    next => exact h
  · intro h
    refine ⟨by split at h <;> omega,?_⟩
    rintro (_|i) hi
    · rw [Nat.zero_add]; apply h0.mpr; split at h <;> omega
    · rw [show i+1+m = i+m+1 by omega, digit, digit, bit, bit, Nat.add_comm i m,
        ← Nat.dvd_add_iff_right (Nat.dvd_refl m)]

/-- A valid primitive three-phase counterexample in the Interop API. -/
theorem counterexample :
    let s := marks PowerTransfer.Eighteen.isSquare
    Valid ant s ∧ ¬ Painted s ∧ pos ant s = X ∧
    LeastLag (PosPeriod ant s) 18 ∧ Highway ant s ∧
    ¬ Steady.Highway (machine ant 2) (encode s 2) := by
  have ok := legal PowerTransfer.Eighteen.isSquare
  have path := follows PowerTransfer.Eighteen.isSquare
  have cls := position_class path
  have hw : Highway ant _ := ⟨38,18,(-1,-1),by decide,by decide,(cls.2 38).mpr (by decide)⟩
  exact ⟨ok,fun paint => squares ((highway_iff (n := 2) rfl ok paint).mp hw),
    path.2,cls.1,hw,squares⟩

end Primitive.LLR
