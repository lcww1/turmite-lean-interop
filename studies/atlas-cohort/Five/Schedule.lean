import Five.Table
import TurmiteInterop.Interruptions

/-! Every positive multiplier, including the unbounded final range.
No rectangle passes at an unlisted lag or with another displacement. -/
namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit
open TurmiteInterop.Interruptions

abbrev key (m : Nat) := min m 19
def initialWait (m : Nat) := firstPass (key m)
def pauses (m : Nat) := gaps (key m)
def drift (m : Nat) := scale (-7,-5) m

theorem certificate {m : Nat} (hm : 0 < m) : valid (key m) = true := by
  have k : key m - 1 < 19 := by unfold key; omega
  have h : valid (key m - 1 + 1) = true :=
    List.all_eq_true.mp verified _ (List.mem_range.mpr k)
  rwa [show key m - 1 + 1 = key m by unfold key; omega] at h

theorem interval_bounds {m : Nat} (hm : 0 < m) :
    TurmiteInterop.Interruptions.valid (initialWait m) 7420 (pauses m) = true := by
  have all : ((List.range 19).all fun n =>
      TurmiteInterop.Interruptions.valid (firstPass (n+1)) 7420 (gaps (n+1))) = true := by decide
  have k : key m - 1 < 19 := by unfold key; omega
  have h := List.all_eq_true.mp all _ (List.mem_range.mpr k)
  rw [show key m - 1 + 1 = key m by unfold key; omega] at h
  exact h

theorem multiples (i m : Nat) (hm : 0 < m) :
    Good band.word (905365+i) (610*m) (drift m) ↔
    initialWait m ≤ i ∧ contains (pauses m) i = false := by
  have inc : (row (key m)).Includes m := by
    unfold Diagonal.Band.Includes row key
    split <;> simp <;> omega
  change Good _ _ _ (scale axis.d m) ↔ _
  rw [Diagonal.Band.sound (K:=13) solver hm inc (certificate hm) i]
  simp [Diagonal.Band.Free,row,initialWait,pauses,contains]
  <;> grind

theorem fixed (S m : Nat) (hm : 0 < m) :
    Good band.word S (610*m) (drift m) ↔
    905365 + initialWait m ≤ S ∧ contains (pauses m) (S-905365) = false := by
  by_cases lo : 905365 ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [multiples i m hm,Nat.add_sub_cancel_left,Nat.add_le_add_iff_left]
  · refine iff_of_false (fun h => ?_) (by omega)
    have h' : 905465 ≤ S := (proved.any_rectangle S).mp ⟨_,_,h⟩
    omega

theorem schedule (S q : Nat) (v : Cell) :
    Good band.word S q v ↔
    0 < q ∧ 610 ∣ q ∧ v = drift (q/610) ∧
    905365 + initialWait (q/610) ≤ S ∧ contains (pauses (q/610)) (S-905365) = false := by
  constructor
  · intro h
    obtain ⟨_,m,hm,rfl,rfl⟩ := (solver.phase.lags h.choose_spec.positive).mp h.choose_spec.readings
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 610)]
    exact ⟨Nat.mul_pos (by decide) hm,⟨m,rfl⟩,rfl,(fixed S m hm).mp h⟩
  rintro ⟨pos,⟨m,rfl⟩,rfl,test⟩
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 610)] at test ⊢
  exact (fixed S m (Nat.pos_of_mul_pos_left pos)).mpr test

theorem interrupted_at (S m : Nat) (hm : 0 < m) :
    TurmiteInterop.Interrupted (fun t => Good band.word t (610*m) (drift m)) S ↔
    905365 ≤ S ∧ contains (pauses m) (S-905365) = true :=
  of_schedule (interval_bounds hm) (fun t => fixed t m hm) S

end AtlasFrontier.Five
