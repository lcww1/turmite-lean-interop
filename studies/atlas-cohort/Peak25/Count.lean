import Peak25.Table

namespace AtlasFrontier.LastFailure.Peak25
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
open TurmiteInterop.Interruptions
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

abbrev key (m : Nat) := min m 87
def initialWait (m : Nat) := firstPass (key m)
def pauses (m : Nat) := gaps (key m)
def drift (m : Nat) := scale (-2,-2) m

theorem certificate {m : Nat} (hm : 0 < m) : valid (key m) = true := by
  have k : key m - 1 < 87 := by unfold key; omega
  have h : valid (key m - 1 + 1) = true :=
    List.all_eq_true.mp verified _ (List.mem_range.mpr k)
  rwa [show key m - 1 + 1 = key m by unfold key; omega] at h

theorem interval_bounds {m : Nat} (hm : 0 < m) :
    TurmiteInterop.Interruptions.valid (initialWait m) 7544 (pauses m) = true := by
  have all : ((List.range 87).all fun n =>
      TurmiteInterop.Interruptions.valid (firstPass (n+1)) 7544 (gaps (n+1))) = true := by decide
  have k : key m - 1 < 87 := by unfold key; omega
  have h := List.all_eq_true.mp all _ (List.mem_range.mpr k)
  rw [show key m - 1 + 1 = key m by unfold key; omega] at h
  exact h

def candidates := [42,51,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86]
def live (i : Nat) := active pauses candidates i

theorem in_range {i m : Nat} (pos : 0 < m)
    (h : contains (pauses m) i = true) : m ∈ candidates := by
  have k : key m - 1 < 87 := by unfold key; omega
  have cases : ((List.range 87).all fun j =>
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

theorem ended {i : Nat} (hi : 7544 ≤ i) : live i = [] := by
  cases e : live i with
  | nil => rfl
  | cons m ms =>
    have h : m ∈ live i := by rw [e]; exact List.mem_cons_self
    have both := (listed i m).mp h
    have := bounds (interval_bounds both.1) both.2
    omega

theorem distinct (i : Nat) : (live i).Nodup :=
  (at_most (rows:=pauses) (candidates:=candidates) (by decide) i).1


end AtlasFrontier.LastFailure.Peak25
