import Loss1662.Count

/-! Assuming the entrance and its exterior, determine all starts,
lags and displacements. No first success is assumed. -/
namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit
open TurmiteInterop.Interruptions

variable {T : Nat} (c : ArrivalWithMarks T)
include c

theorem multiples (i m : Nat) (hm : 0 < m) :
    Good band.word (T+i) (260*m) (drift m) ↔
    initialWait m ≤ i ∧ contains (pauses m) i = false := by
  have inc : (row (key m)).Includes m := by
    unfold Diagonal.Band.Includes row key
    split <;> simp <;> omega
  change Good _ _ _ (scale axis.d m) ↔ _
  rw [Diagonal.Band.sound (K:=72) (solver c) hm inc (certificate hm) i]
  simp [Diagonal.Band.Free,row,initialWait,pauses,contains]
  <;> grind

theorem fixed (S m : Nat) (hm : 0 < m) :
    Good band.word S (260*m) (drift m) ↔
    T + initialWait m ≤ S ∧ contains (pauses m) (S-T) = false := by
  by_cases lo : T ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [multiples c i m hm,Nat.add_sub_cancel_left,Nat.add_le_add_iff_left]
  · refine iff_of_false (fun h => ?_) (by omega)
    have h' : T + 1270 ≤ S := (solver c).early S ⟨_,_,h⟩
    omega

theorem schedule (S q : Nat) (v : Cell) :
    Good band.word S q v ↔
    0 < q ∧ 260 ∣ q ∧ v = drift (q/260) ∧
    T + initialWait (q/260) ≤ S ∧ contains (pauses (q/260)) (S-T) = false := by
  constructor
  · intro h
    obtain ⟨_,m,hm,rfl,rfl⟩ := ((solver c).phase.lags h.choose_spec.positive).mp h.choose_spec.readings
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 260)]
    exact ⟨Nat.mul_pos (by decide) hm,⟨m,rfl⟩,rfl,(fixed c S m hm).mp h⟩
  rintro ⟨pos,⟨m,rfl⟩,rfl,test⟩
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 260)] at test ⊢
  exact (fixed c S m (Nat.pos_of_mul_pos_left pos)).mpr test

theorem interrupted_at (S m : Nat) (hm : 0 < m) :
    TurmiteInterop.Interrupted (fun t => Good band.word t (260*m) (drift m)) S ↔
    T ≤ S ∧ contains (pauses m) (S-T) = true :=
  of_schedule (interval_bounds hm) (fun t => fixed c t m hm) S

/-- All lags, starts and displacements. -/
theorem interruptions (S q : Nat) (v : Cell) :
    TurmiteInterop.Interrupted (fun t => Good band.word t q v) S ↔
    T ≤ S ∧ ∃ m ∈ live (S-T), q = 260*m ∧ v = drift m := by
  constructor
  · intro h
    obtain ⟨t,_,pass⟩ := h.1
    obtain ⟨_,m,pos,rfl,rfl⟩ := ((solver c).phase.lags pass.choose_spec.positive).mp
      pass.choose_spec.readings
    have both := (interrupted_at c S m pos).mp h
    exact ⟨both.1,m,(listed _ _).mpr ⟨pos,both.2⟩,rfl,rfl⟩
  rintro ⟨lo,m,mem,rfl,rfl⟩
  obtain ⟨pos,hit⟩ := (listed _ _).mp mem
  exact (interrupted_at c S m pos).mpr ⟨lo,hit⟩

end AtlasFrontier.LastFailure.Loss1662
