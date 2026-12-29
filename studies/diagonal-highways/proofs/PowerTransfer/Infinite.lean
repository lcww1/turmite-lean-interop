module

public import PowerTransfer.Onset
@[expose] public section

/-!
Finite support is essential. Put phase 3 on the sites of the diagonal
whose block indices are squares. The head follows the very same highway,
but there is no eventual full-trace period of any positive length.
-/
set_option autoImplicit false
namespace PowerTransfer.Eighteen
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Memory
open TurmiteLean.Highways.Short

open Classical in
/-- A phase-3 mark at site q exactly when S q. -/
noncomputable def diagonal (S : Nat → Prop) : State :=
  ⟨(0,0), .north, fun z => if ∃ q, S q ∧ z = site q then 3 else 0⟩

theorem diagonal_compatible (S : Nat → Prop) : Compatible (diagonal S) := by
  refine ⟨rfl,rfl,fun z => ?_⟩
  simp only [diagonal]
  split <;> rfl

section
variable {k : Nat} {hk : 0 < k}

theorem diagonal_valid (hk2 : 2 ≤ k) (S : Nat → Prop) : Valid (rule k hk) (diagonal S) := by
  intro z
  have len : (rule k hk).turns.length = k*3 := length_blocks root k
  rw [len]
  simp only [diagonal]
  split <;> omega

private theorem symbol_zero (S : Nat → Prop) (q : Nat) :
    (diagonal S).symbols (site q) = 0 ↔ ¬ S q := by
  have unique : ∀ j, site q = site j ↔ q = j := by
    intro j
    constructor
    · intro eq
      have h := congrArg Prod.fst eq
      change 2 - (q : Int) = 2 - (j : Int) at h
      omega
    · intro eq; rw [eq]
  simp [diagonal, unique]

/-- At the start of each block, comparing the observed read with the blank
walk recovers the indicator of the mark, even after earlier writes. -/
theorem diagonal_reads (hk2 : 2 ≤ k) (S : Nat → Prop) (q : Nat) :
    machineRead (rule k hk) (diagonal S) (55+18*q) =
      machineRead (rule k hk) blank (55+18*q) ↔ ¬ S q := by
  have ok := diagonal_valid (hk := hk) hk2 S
  have paths : pos (rule k hk) (diagonal S) = pos (rule k hk) blank := by
    rw [path_eq ok (diagonal_compatible S), same_path]
  rw [machineRead_eq ok, machineRead_eq (valid_blank _)]
  change ink _ _ _ (pos _ _ _) = ink _ _ _ (pos _ _ _) ↔ _
  rw [paths, ink_eq_iff ok (valid_blank _) paths, hit hk2]
  exact symbol_zero S q

private theorem blank_block_reads (hk2 : 2 ≤ k) (q d : Nat) :
    machineRead (rule k hk) blank (55+18*(q+d)) = machineRead (rule k hk) blank (55+18*q) := by
  have base := (traceFrom_iff (valid_blank _) _ _ _).mp (blank_trace (hk := hk) hk2)
  rw [machineRead_eq (valid_blank _), machineRead_eq (valid_blank _)]
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.mul_succ, ← Nat.add_assoc]
    exact (base _ (by omega)).2.1.trans ih

/-- A positive machine period forces an eventual period of the initial
mark sequence. No support assumption is used for this implication. -/
theorem periodic_marks (hk2 : 2 ≤ k) {S : Nat → Prop} {A p : Nat} {v : Cell}
    (hp : 0 < p) (tr : traceFrom (rule k hk) (diagonal S) A p v) :
    ∃ d : Nat, 0 < d ∧ p = 18*d ∧ ∀ q, A ≤ q → (S q ↔ S (q+d)) := by
  have ok := diagonal_valid (hk := hk) hk2 S
  have full := (traceFrom_iff ok _ _ _).mp tr
  have path : Translates (rule k hk) (diagonal S) A p v :=
    fun t ht => (full t ht).2.2
  obtain ⟨d,rfl⟩ := divisible ok (diagonal_compatible S) path
  refine ⟨d,by omega,rfl,fun q hq => ?_⟩
  have reads : machineRead (rule k hk) (diagonal S) (55+18*(q+d)) =
      machineRead (rule k hk) (diagonal S) (55+18*q) := by
    rw [machineRead_eq ok, machineRead_eq ok, Nat.mul_add, ← Nat.add_assoc]
    exact (full _ (by omega)).2.1
  have a := diagonal_reads (hk := hk) hk2 S (q+d)
  rw [reads, blank_block_reads hk2 q d, diagonal_reads hk2 S q] at a
  exact ⟨fun h => Classical.byContradiction fun hn => (a.mpr hn) h,
    fun h => Classical.byContradiction fun hn => (a.mp hn) h⟩

def isSquare (q : Nat) : Prop := ∃ n : Nat, q = n*n

/-- There is room for every fixed positive gap between two sufficiently
large consecutive squares. -/
theorem squares_not_periodic (A d : Nat) (hd : 0 < d) :
    ¬ ∀ q, A ≤ q → (isSquare q ↔ isSquare (q+d)) := by
  intro periodic
  let n := A+d
  have late : A ≤ n*n := Nat.le_trans (by unfold n; omega) (Nat.le_mul_self n)
  obtain ⟨m,hm⟩ := (periodic (n*n) late).mp ⟨n,rfl⟩
  by_cases h : m ≤ n
  · have := Nat.mul_le_mul h h
    omega
  · have next : n+1 ≤ m := by omega
    have bound := Nat.mul_le_mul next next
    rw [Nat.succ_mul, Nat.mul_succ] at bound
    have : d ≤ n := by unfold n; omega
    omega

/-- No positive lag works, even if the displacement were allowed to be zero. -/
theorem no_observation (hk2 : 2 ≤ k) {p : Nat} (hp : 0 < p) (v : Cell) :
    ¬ observed (rule k hk) (diagonal isSquare) p v := by
  rintro ⟨A,tr⟩
  obtain ⟨d,hd,_,periodic⟩ := periodic_marks (hk := hk) (S := isSquare) (A := A)
    (v := v) hk2 hp tr
  exact squares_not_periodic A d hd periodic

theorem no_machine_highway (hk2 : 2 ≤ k) :
    ¬ TurmiteInterop.Steady.Highway (controller (rule k hk)) (start (rule k hk) (diagonal isSquare)) := by
  rintro ⟨A,p,u,hp,_,tr⟩
  apply no_observation (hk := hk) hk2 hp (TurmiteInterop.pair u)
  unfold observed
  rw [TurmiteInterop.point_pair]
  exact ⟨A,tr⟩

end

/-- Dropping finite paint from highway_iff would make it false. The valid
word-side path is unchanged, including the exact onset, while the finite
control on the corresponding encoded board has no highway. -/
theorem finite_paint_essential (k : Nat) (hk2 : 2 ≤ k) :
    let w := rule k (by omega)
    let s := diagonal isSquare
    Valid w s ∧ ¬ Painted s ∧ pos w s = pos w blank ∧
    (∀ A, Translates w s A 18 (-1,-1) ↔ 38 ≤ A) ∧ Highway w s ∧
    ¬ TurmiteInterop.Steady.Highway (controller w) (start w s) := by
  let w := rule k (by omega)
  have ok : Valid w (diagonal isSquare) := diagonal_valid hk2 _
  have h := diagonal_compatible isSquare
  have exactOnset := exact_path_onset ok h
  refine ⟨ok,?_,?_,exactOnset,⟨38,18,(-1,-1),by decide,by decide,
    (exactOnset 38).mpr (by decide)⟩,no_machine_highway hk2⟩
  · intro paint
    exact no_observation hk2 (by decide : 0 < 18) _ (observed_eighteen ok paint h)
  · change pos w _ = pos w _
    rw [path_eq ok h, same_path]

end PowerTransfer.Eighteen
