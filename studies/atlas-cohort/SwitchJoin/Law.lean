import Opposite

/-! A failed rectangle can be a late first success or an actual
interruption. Quantify over all lags and drifts and require success
both before and after the failure, at that very lag and drift. -/
namespace AtlasFrontier.SwitchGuard.SwitchRecord
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure LastFailure.Switch
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

def Interrupted (w : Word) (S q : Nat) (v : Cell) : Prop :=
  (∃ t, t < S ∧ Good w t q v) ∧ ¬ Good w S q v ∧ ∃ u, S < u ∧ Good w u q v

def NE (i q : Nat) (v : Cell) :=
  q = 124 ∧ v = (2,-2) ∧ 8 ≤ i ∧ i < 122

def SW (i q : Nat) (v : Cell) :=
  (q = 496 ∧ v = (8,-8) ∧ 273 ≤ i ∧ i < 357) ∨
  (q = 620 ∧ v = (10,-10) ∧ 149 ≤ i ∧ i < 357)

variable {T : Nat} (hit : Entrance T)
include hit

private theorem between (i m : Nat) (hm : 0 < m) :
    Interrupted band.word (T+i) (124*m) (scale (2,-2) m) ↔
      (m = 1 ∧ 8 ≤ i ∧ i < 122) ∨ (m = 4 ∧ 273 ≤ i ∧ i < 357) ∨
        (m = 5 ∧ 149 ≤ i ∧ i < 357) := by
  have test := fun j => multiples hit j m hm
  constructor
  · rintro ⟨⟨t,lt,earlier⟩,bad,_⟩
    have le := ((any_lag hit t).mp ⟨_,_,earlier⟩).1
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    have prev := (test j).mp earlier
    have no := mt (test i).mpr bad
    unfold Clear at prev no
    omega
  · intro h
    refine ⟨?_,fun p => ?_,T+357,by omega,(test 357).mpr (by unfold Clear; omega)⟩
    · by_cases one : m = 1
      · exact ⟨T+0,by omega,(test 0).mpr (by unfold Clear; omega)⟩
      · exact ⟨T+122,by omega,(test 122).mpr (by unfold Clear; omega)⟩
    · have ok := (test i).mp p
      unfold Clear at ok
      omega

theorem interrupted (S q : Nat) (v : Cell) :
    Interrupted band.word S q v ↔ T ≤ S ∧ (NE (S-T) q v ∨ SW (S-T) q v) := by
  constructor
  · intro gap
    obtain ⟨t,lt,good⟩ := gap.1
    obtain ⟨le,pos,dvd,rfl,_⟩ := (LastFailure.Switch.all hit t q v).mp good
    obtain ⟨m,rfl⟩ := dvd
    rw [Nat.mul_div_cancel_left m (by decide : 0 < 124)] at *
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ S by omega)
    rw [Nat.add_sub_cancel_left]
    refine ⟨by omega,?_⟩
    rcases (between hit i m (by omega)).mp gap with ⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,a,b⟩
    · exact .inl ⟨rfl,by decide,a,b⟩
    · exact .inr (.inl ⟨rfl,by decide,a,b⟩)
    · exact .inr (.inr ⟨rfl,by decide,a,b⟩)
  · rintro ⟨lo,h⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [Nat.add_sub_cancel_left] at h
    rcases h with ⟨rfl,rfl,a,b⟩|⟨rfl,rfl,a,b⟩|⟨rfl,rfl,a,b⟩
    · exact (between hit i 1 (by decide)).mpr (by omega)
    · exact (between hit i 4 (by decide)).mpr (by omega)
    · exact (between hit i 5 (by decide)).mpr (by omega)

theorem side (S q : Nat) (v : Cell) (ne : Bool) (gap : Interrupted band.word S q v) :
    Opposite.Hit ne band.word S q v ↔
      (ne = true ∧ NE (S-T) q v) ∨ (ne = false ∧ SW (S-T) q v) := by
  obtain ⟨lo,h⟩ := (interrupted hit S q v).mp gap
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [Nat.add_sub_cancel_left] at h ⊢
  rcases h with ⟨rfl,rfl,a,b⟩|⟨rfl,rfl,a,b⟩|⟨rfl,rfl,a,b⟩
  · simpa [NE,SW,a,b,scale] using Opposite.SameRule.north_only hit ne i ⟨a,b⟩
  · simpa [NE,SW,a,b,scale] using
      Opposite.SameRule.south_only hit ne 4 i (.inl ⟨rfl,a,b⟩)
  · simpa [NE,SW,a,b,scale] using
      Opposite.SameRule.south_only hit ne 5 i (.inr ⟨rfl,a,b⟩)

end AtlasFrontier.SwitchGuard.SwitchRecord
