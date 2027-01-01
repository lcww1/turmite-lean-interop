import Five.Schedule

/-! Count distinct interrupted lags, excluding initial waits. An admissible
multiplier determines both the lag and the displacement uniquely. -/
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

def candidates := [3,4,5,6,7,8,9,18]
def live (i : Nat) := active pauses candidates i

theorem in_range {i m : Nat} (pos : 0 < m)
    (h : contains (pauses m) i = true) : m ∈ candidates := by
  have k : key m - 1 < 19 := by unfold key; omega
  have cases : ((List.range 19).all fun j =>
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

/-- All lags, starts and displacements. -/
theorem interruptions (S q : Nat) (v : Cell) :
    TurmiteInterop.Interrupted (fun t => Good band.word t q v) S ↔
    905365 ≤ S ∧ ∃ m ∈ live (S-905365), q = 610*m ∧ v = drift m := by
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

theorem ended {i : Nat} (hi : 7420 ≤ i) : live i = [] := by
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
  if 3016 ≤ i ∧ i < 3048 then decide (live i = [3,4,5,6,7])
  else decide ((live i).length < 5)

theorem peak_checked : (List.range 7420).all checkPeak = true := by decide +kernel

theorem maximum (i : Nat) : (live i).length ≤ 5 ∧
    ((live i).length = 5 ↔ 3016 ≤ i ∧ i < 3048) ∧
    (3016 ≤ i → i < 3048 → live i = [3,4,5,6,7]) := by
  by_cases h : i < 7420
  · have test := List.all_eq_true.mp peak_checked i (List.mem_range.mpr h)
    unfold checkPeak at test
    split at test
    · rw [of_decide_eq_true test]
      simp; omega
    · have := of_decide_eq_true test
      exact ⟨by omega,by omega,by intro;intro;exfalso;omega⟩
  rw [ended (by omega)]
  simp; omega

def profile := (List.range 7420).map fun i => (live i).length

theorem totals : profile.sum = 13600 ∧ (profile.filter (· != 0)).length = 5508 ∧
    [1,2,3,4,5].map (fun n => profile.count n) = [1536,1188,1480,1272,32] := by
  decide +kernel

end AtlasFrontier.Five
