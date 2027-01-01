import Short3000.Exceptional
import Short3500.Exceptional

/-! Compare the two successful multiplier sets at equal offsets from the
two observational onsets, scaling each walk's own period and drift. -/
namespace AtlasFrontier.Short3500.Compare
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LLRLRRLLLRLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

/-- The R moves from turn 8 to turn 10. -/
theorem exchanged :
    Short3000.LLRLRRLRLLLRR.band.word.turns.take 7 = band.word.turns.take 7 ∧
    (Short3000.LLRLRRLRLLLRR.band.word.turns.drop 7).take 3 = [.right,.left,.left] ∧
    (band.word.turns.drop 7).take 3 = [.left,.left,.right] ∧
    Short3000.LLRLRRLRLLLRR.band.word.turns.drop 10 = band.word.turns.drop 10 ∧
    Short3000.LLRLRRLRLLLRR.band.drift = (2,2) ∧ band.drift = (-2,-2) :=
  by decide +kernel

def P224 (i m : Nat) := Short3000.LLRLRRLRLLLRR.Pass m (2855905+i)
def P232 (i m : Nat) := Pass m (3242097+i)

variable {i m : Nat}

theorem early_bound (lo : 0 < m) (hi : i ≤ 1030) (ok : P224 i m) : m ≤ 21 := by
  have cap := (Short3000.LLRLRRLRLLLRR.schedule i m lo).mp ok
  unfold Short3000.LLRLRRLRLLLRR.ceiling at cap
  grind only

theorem inclusion (lo : 0 < m) (ok : P224 i m) : P232 i m :=
  (schedule i m lo).mpr ((Nat.le_total 1030 i).imp_right fun hi =>
    Nat.le_trans (early_bound lo hi ok) (Nat.le_trans (by decide) (lower i)))

/-- Before the two schedules agree there are always at least two
consecutive multipliers that work only for the 232-period walk. -/
theorem strict (i : Nat) :
    (∃ m, 0 < m ∧ P232 i m ∧ P232 i (m+1) ∧ ¬ P224 i m ∧ ¬ P224 i (m+1)) ↔
    i < 2409 := by
  constructor
  · rintro ⟨m,lo,_,_,no,_⟩
    exact Nat.lt_of_not_ge (fun h =>
      no ((Short3000.LLRLRRLRLLLRR.schedule i m lo).mpr (Or.inl h)))
  intro hi
  rcases Nat.le_total i 1030 with h|h
  · refine ⟨22,by decide,(schedule i 22 (by decide)).mpr (Or.inr ?_),
      (schedule i 23 (by decide)).mpr (Or.inr (lower i)),?_,?_⟩
    · exact Nat.le_trans (by decide) (lower i)
    · exact fun ok => (by decide : ¬ 22 ≤ 21) (early_bound (by decide) h ok)
    · exact fun ok => (by decide : ¬ 23 ≤ 21) (early_bound (by decide) h ok)
  have blocked (n : Nat) (big : 27 ≤ n) : ¬ P224 i n := by
    intro ok
    have := (Short3000.LLRLRRLRLLLRR.schedule i n (by omega)).mp ok
    have := Short3000.LLRLRRLRLLLRR.bounded i
    omega
  exact ⟨27,by decide,(schedule i 27 (by decide)).mpr (Or.inl h),
    (schedule i 28 (by decide)).mpr (Or.inl h),blocked 27 (by decide),blocked 28 (by decide)⟩

theorem equal (i : Nat) : (∀ m, 0 < m → (P224 i m ↔ P232 i m)) ↔ 2409 ≤ i := by
  constructor
  · intro eq
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨m,lo,yes,_,no,_⟩ := (strict i).mpr h
    exact no ((eq m lo).mpr yes)
  intro h m lo
  exact ⟨inclusion lo,fun _ =>
    (Short3000.LLRLRRLRLLLRR.schedule i m lo).mpr (Or.inl h)⟩

/-- At each fixed positive multiplier the first 232 success is earlier
relative to its own observational onset. -/
theorem earlier (lo : 0 < m) : ∃ i, P232 i m ∧ ∀ j, j ≤ i → ¬ P224 j m := by
  by_cases small : m ≤ 25
  · refine ⟨0,(schedule 0 m lo).mpr (Or.inr small),?_⟩
    intro j z yes
    obtain rfl : j = 0 := by omega
    have := (Short3000.LLRLRRLRLLLRR.schedule 0 m lo).mp yes
    change 2409 ≤ 0 ∨ m ≤ 0 at this
    omega
  exact ⟨1030,(schedule 1030 m lo).mpr (Or.inl (Nat.le_refl _)),fun j hi yes =>
    small (Nat.le_trans (early_bound lo hi yes) (by decide))⟩

end AtlasFrontier.Short3500.Compare
