import Ten.Table
import TurmiteInterop.Interruptions

/-! Count distinct interrupted lags, excluding initial waits. An admissible
multiplier determines both the lag and the displacement uniquely. -/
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

abbrev key (m : Nat) := min m 25
def initialWait (m : Nat) := firstPass (key m)
def pauses (m : Nat) := gaps (key m)
def drift (m : Nat) := scale (2,2) m

theorem certificate {m : Nat} (hm : 0 < m) : valid (key m) = true := by
  have k : key m - 1 < 25 := by unfold key; omega
  have h : valid (key m - 1 + 1) = true :=
    List.all_eq_true.mp verified _ (List.mem_range.mpr k)
  rwa [show key m - 1 + 1 = key m by unfold key; omega] at h

theorem interval_bounds {m : Nat} (hm : 0 < m) :
    TurmiteInterop.Interruptions.valid (initialWait m) 3096 (pauses m) = true := by
  have all : ((List.range 25).all fun n =>
      TurmiteInterop.Interruptions.valid (firstPass (n+1)) 3096 (gaps (n+1))) = true := by decide
  have k : key m - 1 < 25 := by unfold key; omega
  have h := List.all_eq_true.mp all _ (List.mem_range.mpr k)
  rw [show key m - 1 + 1 = key m by unfold key; omega] at h
  exact h

def candidates := [2,3,4,5,6,7,8,9,10,11,12,13,14,24]
def live (i : Nat) := active pauses candidates i

theorem in_range {i m : Nat} (pos : 0 < m)
    (h : contains (pauses m) i = true) : m ∈ candidates := by
  have k : key m - 1 < 25 := by unfold key; omega
  have cases : ((List.range 25).all fun j =>
      decide (j+1 ∈ candidates) || (gaps (j+1)).isEmpty) = true := by decide
  have e := List.all_eq_true.mp cases _ (List.mem_range.mpr k)
  rw [show key m - 1 + 1 = key m by unfold key;omega] at e
  simp only [Bool.or_eq_true,decide_eq_true_eq] at e
  rcases e with mem|empty
  · simp [key,candidates] at mem ⊢
    omega
  · simp [List.isEmpty_iff] at empty
    simp [pauses,empty,contains] at h

theorem listed (i m : Nat) :
    m ∈ live i ↔ 0 < m ∧ contains (pauses m) i = true := by
  rw [live,active,List.mem_filter]
  constructor
  · rintro ⟨h,c⟩
    refine ⟨?_,c⟩
    simp [candidates] at h
    omega
  · exact fun h => ⟨in_range h.1 h.2,h.2⟩

theorem ended {i : Nat} (hi : 3096 ≤ i) : live i = [] := by
  cases e : live i with
  | nil => rfl
  | cons m ms =>
    have h : m ∈ live i := by rw [e]; exact List.mem_cons_self
    have both := (listed i m).mp h
    have := bounds (interval_bounds both.1) both.2
    omega

theorem distinct (i : Nat) : (live i).Nodup :=
  (at_most (rows:=pauses) (candidates:=candidates) (by decide) i).1

def checkPeak (i : Nat) :=
  if 2674 ≤ i ∧ i < 2752 then decide (live i = [5,6,7,8,9,10,11,12,13,14])
  else decide ((live i).length < 10)

theorem peak_checked : (List.range 3096).all checkPeak = true := by decide +kernel

theorem maximum (i : Nat) : (live i).length ≤ 10 ∧
    ((live i).length = 10 ↔ 2674 ≤ i ∧ i < 2752) ∧
    (2674 ≤ i → i < 2752 → live i = [5,6,7,8,9,10,11,12,13,14]) := by
  by_cases h : i < 3096
  · have test := List.all_eq_true.mp peak_checked i (List.mem_range.mpr h)
    unfold checkPeak at test
    split at test
    · rw [of_decide_eq_true test]
      simp; omega
    · have := of_decide_eq_true test
      exact ⟨by omega,by omega,by intro;intro;exfalso;omega⟩
  rw [ended (by omega)]
  simp; omega

def profile := (List.range 3096).map fun i => (live i).length

theorem totals : profile.sum = 12728 ∧ (profile.filter (· != 0)).length = 2854 ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun n => profile.count n) = [316, 464, 424, 424, 316, 250, 172, 238, 172, 78] := by
  decide +kernel

end AtlasFrontier.Ten
