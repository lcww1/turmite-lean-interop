import Ten.Failures
import Ten.Entry

/-! # Ten simultaneous interruptions from the blank board

Use schedule for absolute times and arbitrary positive lags, at_peak for
the distinction between a failure before and after first success, and
locate for the sizes and common cells throughout the finite census. -/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR
set_option autoImplicit false
attribute [local irreducible] orbit

theorem clocks (S : Nat) :
    (Translation.Positions band.word (2,2) 172 S ↔ 9619992 ≤ S) ∧
    (Translation.Poses band.word (2,2) 172 S ↔ 9619993 ≤ S) ∧
    (Translation.Events band.word (2,2) 172 S ↔ 9620165 ≤ S) ∧
    (Good band.word S 172 (2,2) ↔ 9620165 ≤ S) := by
  obtain ⟨a,b,c⟩ := boundary.onsets proved.events
  exact ⟨a S,b S,c S,proved.rectangle S⟩

/-- Relative left/right turns can repeat before the full read phases. -/
theorem turn_clock (S : Nat) :
    (∃ q, 0 < q ∧ ∀ t, S ≤ t →
      relativeTurn band.word (t+q) = relativeTurn band.word t) ↔ 9619993 ≤ S :=
  (entry.clocks S).2.2.1

/-- A common witness must work at *every* interrupted lag. -/
theorem meaning (i : Nat) (z : Cell) :
    Common i z ↔ ∀ q v, TurmiteInterop.Interrupted (fun t => Good band.word t q v) (9620165+i) →
      ∃ j l r, Clash band.word (9620165+i) q v j z l r := by
  constructor
  · intro h q v a
    have b := (interruptions _ _ _).mp a
    rw [Nat.add_sub_cancel_left] at b
    obtain ⟨_,m,hm,rfl,rfl⟩ := b
    exact h m hm
  intro h m hm
  apply h _ _ ((interruptions _ _ _).mpr ?_)
  rw [Nat.add_sub_cancel_left]
  exact ⟨by omega,m,hm,rfl,rfl⟩

theorem exact_pairs {i m j l r : Nat} (pos : 0 < m) (z : Cell) :
    Clash band.word (9620165+i) (172*m) (drift m) j z l r ↔
      (j,z) ∈ pairs (box i) m ∧ ink z = l ∧ ink (next m z) = r :=
  literal pos solver seg9620165 z

theorem no_witness_iff (i : Nat) :
    (2 ≤ (live i).length ∧ ¬ ∃ z, Common i z) ↔ emptyAt i :=
  missing solver seg9620165 i

theorem contrast (i : Nat) (z : Cell) :
    (window 1 i → ¬ Common i z) ∧
    (window 2 i → (Common i z ↔ z = (106,-81))) ∧
    (window 3 i → (Common i z ↔ z = (108,-79))) :=
  equal_windows solver seg9620165 z

theorem peak_iff {i : Nat} (h : window 15 i) (z : Cell) :
    Common i z ↔ z = (132,-49) := peak_site solver seg9620165 h z

/-- The same earlier-board cell is the unique solution even when all
780 tests are intersected, with no restriction on the copy index. -/
theorem all_780 (z : Cell) :
    (∀ i, 2674 ≤ i → i < 2752 → ∀ m, 5 ≤ m → m ≤ 14 → Unequal i m z) ↔ z = (132,-49) := by
  have aux {i : Nat} (a : 2674 ≤ i) (b : i < 2752) :
      (∀ m, 5 ≤ m → m ≤ 14 → Unequal i m z) ↔ Common i z := by
    unfold Common
    rw [(maximum i).2.2 a b]
    constructor
    · intro h m hm
      simp at hm
      exact h m (by omega) (by omega)
    intro h m lo hi
    exact h m (by simp;omega)
  constructor
  · intro h
    have start : window 15 2674 := by unfold window; decide
    exact (peak_iff start z).mp
      ((aux (by decide) (by decide)).mp (h _ (by decide) (by decide)))
  intro eq i lo hi
  exact (aux lo hi).mpr ((peak_iff ⟨lo,hi⟩ z).mpr eq)

theorem original_box {i m : Nat} (h : window 15 i) (hm : m ∈ live i) :
    Clash band.word (9620165+i) (172*m) (drift m) 0 (132,-49) 1 0 :=
  (exact_pairs ((listed i m).mp hm).1 _).mpr (peak_read h hm)

theorem no_later_copies {i m j l r : Nat} {z : Cell} (hm : m ∈ live i)
    (c : Clash band.word (9620165+i) (172*m) (drift m) j z l r) : j ≤ 2 :=
  depth hm ((exact_pairs ((listed i m).mp hm).1 z).mp c).1

def InterruptedLag (i q : Nat) :=
  ∃ v, TurmiteInterop.Interrupted (fun t => Good band.word t q v) (9620165+i)

theorem lag_iff (i q : Nat) : InterruptedLag i q ↔ ∃ m ∈ live i, q = 172*m := by
  unfold InterruptedLag
  simp only [interruptions,Nat.add_sub_cancel_left,Nat.le_add_right,true_and]
  constructor
  · rintro ⟨v,m,h,e,_⟩
    exact ⟨m,h,e⟩
  rintro ⟨m,h,e⟩
  exact ⟨_,m,h,e,rfl⟩

theorem overlap (i : Nat) : 2 ≤ (live i).length ↔
    ∃ q r, q ≠ r ∧ InterruptedLag i q ∧ InterruptedLag i r := by
  simp only [lag_iff]
  have dis := distinct i
  cases hs : live i with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => simp
    | cons b bs =>
      rw [hs] at dis
      have ne : a ≠ b := fun eq => (List.nodup_cons.mp dis).1 (by rw [eq];simp)
      exact iff_of_true (by simp) ⟨172*a,172*b,by omega,
        ⟨a,by simp,rfl⟩,⟨b,by simp,rfl⟩⟩

theorem missing_exactly (i : Nat) :
    ((∃ q r, q ≠ r ∧ InterruptedLag i q ∧ InterruptedLag i r) ∧ ¬ ∃ z, Common i z) ↔
      emptyAt i := by rw [← overlap,no_witness_iff]

/-- A single cell in the original rectangle explains every failed
admissible multiplier at the peak, including the unbounded initial waits. -/
theorem peak_unbounded {i m : Nat} (h : window 15 i) (hm : 5 ≤ m) :
    Clash band.word (9620165+i) (172*m) (drift m) 0 (132,-49) 1 0 := by
  have eq := (peak_groups h).1
  have nonempty : live i ≠ [] := by rw [eq]; decide
  by_cases low : m ≤ 14
  · apply original_box h
    rw [eq]
    simp [peak]
    omega
  have wait : i < initialWait m :=
    Nat.lt_of_lt_of_le (show i < 2754 by unfold window at h; omega)
      ((first_bounds (m:=m) (by omega)).2 (by omega))
  have c := waiting_clash nonempty (by unfold window at h; omega)
    ((peak_iff h _).mpr rfl) (by omega) wait
  rwa [show ink (132,-49) = 1 by decide +kernel] at c

set_option maxHeartbeats 8000000

/-- Requiring one witness across all failed multiples changes the
existence answer at precisely 78 overlapping starts. -/
theorem waits_change (i : Nat) :
    (2 ≤ (live i).length ∧ (∃ z, Common i z) ∧ ¬ ∃ z, EveryFailure i z) ↔
    94 ≤ i ∧ i < 172 := by
  have small : ∀ j ∈ List.range 172, (2 ≤ (live j).length ↔ 94 ≤ j) ∧
      (94 ≤ j → shared (box j) (live j) = [(106,-81)]) := by
    exact fun j hj => of_decide_eq_true (List.all_eq_true.mp (show
      (List.range 172).all (fun k => decide ((2 ≤ (live k).length ↔ 94 ≤ k) ∧
        (94 ≤ k → shared (box k) (live k) = [(106,-81)]))) = true by decide +kernel) j hj)
  constructor
  · rintro ⟨n,⟨z,h⟩,none⟩
    have ne : live i ≠ [] := by intro e; simp [e] at n
    have early : i < 172 := Nat.lt_of_not_ge fun late =>
      none ⟨z,(every_failure_iff ne z).mpr ⟨late,h⟩⟩
    exact ⟨(small i (List.mem_range.mpr early)).1.mp n,early⟩
  rintro ⟨lo,hi⟩
  obtain ⟨eq,cell⟩ := small i (List.mem_range.mpr hi)
  have n := eq.mpr lo
  have ne : live i ≠ [] := by intro e; simp [e] at n
  refine ⟨n,⟨(106,-81),(common_iff solver seg9620165 ne _).mpr ?_⟩,?_⟩
  · rw [cell lo];exact List.mem_cons_self
  · rintro ⟨z,h⟩
    exact Nat.not_le_of_lt hi ((every_failure_iff ne z).mp h).1

/-- If even one interruption counts, there are 66 additional starts
in the first period where including initial waits changes the answer. -/
theorem waits_change_any (i : Nat) :
    (live i ≠ [] ∧ (∃ z, Common i z) ∧ ¬ ∃ z, EveryFailure i z) ↔
    28 ≤ i ∧ i < 172 := by
  by_cases late : 172 ≤ i
  · exact iff_of_false (fun ⟨ne,⟨z,h⟩,absent⟩ =>
      absent ⟨z,(every_failure_iff ne z).mpr ⟨late,h⟩⟩) (by omega)
  have test : (List.range 172).all (fun k =>
      decide ((live k ≠ [] ↔ 28 ≤ k) ∧ (28 ≤ k → shared (box k) (live k) ≠ []))) = true :=
    by decide +kernel
  obtain ⟨eq,cells⟩ := of_decide_eq_true
    (List.all_eq_true.mp test i (List.mem_range.mpr (by omega)))
  constructor
  · exact fun h => ⟨eq.mp h.1,by omega⟩
  rintro ⟨lo,_⟩
  have ne := eq.mpr lo
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (cells lo)
  refine ⟨ne,⟨z,(common_iff solver seg9620165 ne _).mpr hz⟩,?_⟩
  rintro ⟨u,h⟩
  exact late ((every_failure_iff ne u).mp h).1

end AtlasFrontier.Ten
