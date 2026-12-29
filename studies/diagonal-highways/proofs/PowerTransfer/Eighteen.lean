module

public import PowerTransfer.Lifts
public import TurmiteLean.Highways.LLRLLR
@[expose] public section

/-!
The 18-move certificate for LLRLLR feeds the literal-power theorem of the Short
study. Projecting a finite seed to the blank three-phase tape need not make
the larger tape blank. We characterize the full observed translation spectrum.
-/
set_option autoImplicit false
namespace PowerTransfer.Eighteen
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Memory
open TurmiteLean.Highways.Short

def root : Word := ⟨[.left, .left, .right], by decide⟩
abbrev rule (k : Nat) (hk : 0 < k) : Word := power root k hk

/-- North at the origin. Each initial phase is a multiple of three. -/
abbrev Compatible (s : State) := Projects root.turns.length s blank

def southwest (q : Nat) : Cell := (-(q : Int), -(q : Int))

/-- Short.same_translation lets us use the existing double-word certificate
even for the three-phase root, before lifting to another power and tape. -/
theorem root_translation (A p : Nat) (v : Cell) :
    Translates root blank A p v ↔
    ∀ t, A ≤ t → (LLRLLR.trace [] (t+p)).cell = shift v (LLRLLR.trace [] t).cell := by
  rw [← same_translation root 2 (by decide)]
  have literal : power root 2 (by decide) = LLRLLR.rule [] := rfl
  rw [literal]
  simp only [Translates, pos, walk_blank, LLRLLR.trace, State.observe]

variable {k : Nat} {hk : 0 < k} {s : State} {A p : Nat} {v : Cell}

/-- The positional onset stays exactly 38, regardless of higher phases. -/
theorem exact_path_onset (ok : Valid (rule k hk) s) (h : Compatible s) (A : Nat) :
    Translates (rule k hk) s A 18 (-1,-1) ↔ 38 ≤ A := by
  rw [translates_iff ok h, root_translation, ← LLRLLR.exact_path_onset [] A]
  simp [LLRLLR.southwest, shift, Int.sub_eq_add_neg]

theorem divisible (ok : Valid (rule k hk) s) (h : Compatible s)
    (tr : Translates (rule k hk) s A p v) : 18 ∣ p := by
  rw [translates_iff ok h, root_translation] at tr
  exact LLRLLR.period_multiple_of_eighteen [] A p v.1
    (fun t ht => congrArg Prod.fst (tr t ht))

/-- Iterate the known period at the same positional threshold. -/
theorem blocks_translate (ok : Valid (rule k hk) s) (h : Compatible s) (q : Nat) :
    Translates (rule k hk) s 38 (18*q) (southwest q) := by
  have base := (exact_path_onset ok h 38).mpr (Nat.le_refl _)
  induction q with
  | zero => intro t _; simp [southwest, shift]
  | succ q ih =>
    intro t ht
    rw [Nat.mul_succ, ← Nat.add_assoc, base _ (by omega), ih t ht]
    apply Prod.ext <;> simp [shift, southwest] <;> omega

/-- Every positional lag fixes its drift uniquely, including at lag zero. -/
theorem position_spectrum (ok : Valid (rule k hk) s) (h : Compatible s) (p : Nat) (v : Cell) :
    (∃ A, Translates (rule k hk) s A p v) ↔
      ∃ q : Nat, p = 18*q ∧ v = southwest q := by
  constructor
  · rintro ⟨A,tr⟩
    obtain ⟨q,rfl⟩ := divisible ok h tr
    refine ⟨q,rfl,?_⟩
    have both := (tr (max A 38) (by omega)).symm.trans
      (blocks_translate ok h q (max A 38) (by omega))
    exact Prod.ext (Int.add_left_cancel (congrArg Prod.fst both))
      (Int.add_left_cancel (congrArg Prod.snd both))
  · rintro ⟨q,rfl,rfl⟩
    exact ⟨38, blocks_translate ok h q⟩

theorem lag_iff (ok : Valid (rule k hk) s) (paint : Painted s)
    (h : Compatible s) (p : Nat) : lags (rule k hk) s p ↔ 0 < p ∧ 18 ∣ p := by
  rw [← periods ok paint]
  constructor
  · rintro ⟨hp,_,_,_,tr⟩
    exact ⟨hp,divisible ok h tr⟩
  · rintro ⟨hp,q,rfl⟩
    refine ⟨hp,southwest q,?_,38,blocks_translate ok h q⟩
    simp [southwest]
    omega

/-- The least positive lag of the actual machine trace, including its old phase. -/
theorem least_eighteen (ok : Valid (rule k hk) s) (paint : Painted s) (h : Compatible s) :
    TurmiteInterop.LeastLag (lags (rule k hk) s) 18 := by
  apply (least ok paint 18).mp
  refine ⟨⟨by decide,(-1,-1),by decide,38,(exact_path_onset ok h 38).mpr (by decide)⟩,?_⟩
  rintro p ⟨hp,_,_,_,tr⟩
  exact Nat.le_of_dvd hp (divisible ok h tr)

/-- At each positive lag and nonzero displacement the characterization is exact. -/
theorem spectrum (ok : Valid (rule k hk) s) (paint : Painted s) (h : Compatible s)
    (hp : 0 < p) (hv : v ≠ (0,0)) :
    observed (rule k hk) s p v ↔ ∃ q : Nat, 0 < q ∧ p = 18*q ∧ v = southwest q := by
  rw [← transfer ok paint hp hv, position_spectrum ok h]
  constructor
  · rintro ⟨q,hq,e⟩
    exact ⟨q,by omega,hq,e⟩
  · rintro ⟨q,_,hq,e⟩
    exact ⟨q,hq,e⟩

theorem observed_eighteen (ok : Valid (rule k hk) s) (paint : Painted s)
    (h : Compatible s) : observed (rule k hk) s 18 (-1,-1) :=
  (spectrum ok paint h (by decide) (by decide)).mpr ⟨1,by decide,rfl,rfl⟩

end PowerTransfer.Eighteen
