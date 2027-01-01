import Ten.Entrance
import Ten.Count
import TurmiteInterop.Interruptions

/-! Every positive multiplier, including the unbounded final range.
No rectangle passes at an unlisted lag or with another displacement. -/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit
open TurmiteInterop.Interruptions

theorem multiples (i m : Nat) (hm : 0 < m) :
    Good band.word (9620165+i) (172*m) (drift m) ↔
    initialWait m ≤ i ∧ contains (pauses m) i = false := by
  have inc : (row (key m)).Includes m := by
    unfold Diagonal.Band.Includes row key
    split <;> simp <;> omega
  change Good _ _ _ (scale axis.d m) ↔ _
  rw [Diagonal.Band.sound (K:=18) solver hm inc (certificate hm) i]
  simp [Diagonal.Band.Free,row,initialWait,pauses,contains]
  <;> grind

theorem fixed (S m : Nat) (hm : 0 < m) :
    Good band.word S (172*m) (drift m) ↔
    9620165 + initialWait m ≤ S ∧ contains (pauses m) (S-9620165) = false := by
  by_cases lo : 9620165 ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [multiples i m hm,Nat.add_sub_cancel_left,Nat.add_le_add_iff_left]
  · refine iff_of_false (fun h => ?_) (by omega)
    have h' : 9620165 ≤ S := (proved.any_rectangle S).mp ⟨_,_,h⟩
    omega

theorem schedule (S q : Nat) (v : Cell) :
    Good band.word S q v ↔
    0 < q ∧ 172 ∣ q ∧ v = drift (q/172) ∧
    9620165 + initialWait (q/172) ≤ S ∧ contains (pauses (q/172)) (S-9620165) = false := by
  constructor
  · intro h
    obtain ⟨_,m,hm,rfl,rfl⟩ := (solver.phase.lags h.choose_spec.positive).mp h.choose_spec.readings
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 172)]
    exact ⟨Nat.mul_pos (by decide) hm,⟨m,rfl⟩,rfl,(fixed S m hm).mp h⟩
  rintro ⟨pos,⟨m,rfl⟩,rfl,test⟩
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 172)] at test ⊢
  exact (fixed S m (Nat.pos_of_mul_pos_left pos)).mpr test

theorem interrupted_at (S m : Nat) (hm : 0 < m) :
    TurmiteInterop.Interrupted (fun t => Good band.word t (172*m) (drift m)) S ↔
    9620165 ≤ S ∧ contains (pauses m) (S-9620165) = true :=
  of_schedule (interval_bounds hm) (fun t => fixed t m hm) S

/-- All lags, starts and displacements. -/
theorem interruptions (S q : Nat) (v : Cell) :
    TurmiteInterop.Interrupted (fun t => Good band.word t q v) S ↔
    9620165 ≤ S ∧ ∃ m ∈ live (S-9620165), q = 172*m ∧ v = drift m := by
  constructor
  · intro h
    obtain ⟨t,_,pass⟩ := h.1
    obtain ⟨_,m,pos,rfl,rfl⟩ := (solver.phase.lags pass.choose_spec.positive).mp
      pass.choose_spec.readings
    have both := (interrupted_at S m pos).mp h
    exact ⟨both.1,m,(listed _ _).mpr ⟨pos,both.2⟩,rfl,rfl⟩
  rintro ⟨lo,m,mem,rfl,rfl⟩
  obtain ⟨pos,hit⟩ := (listed _ _).mp mem
  exact (interrupted_at S m pos).mpr ⟨lo,hit⟩

end AtlasFrontier.Ten
