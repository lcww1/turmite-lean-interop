import SwitchJoin.Law

/-! A finite list of interrupted lags at each start. Derived from
the unbounded statement, with the unique drift supplied separately. -/
namespace AtlasFrontier.SwitchGuard.SwitchRecord
open TurmiteLean LastFailure.Switch
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def lags (i : Nat) :=
  (if 8 ≤ i ∧ i < 122 then [124] else []) ++
  (if 273 ≤ i ∧ i < 357 then [496] else []) ++
  (if 149 ≤ i ∧ i < 357 then [620] else [])

theorem distinct (i : Nat) : (lags i).Nodup ∧ (lags i).length ≤ 2 := by
  unfold lags
  split <;> split <;> split <;> first | omega | decide

theorem enumerate {T : Nat} (hit : Entrance T) (S q : Nat) (v : Cell) :
    Interrupted band.word S q v ↔
    T ≤ S ∧ S < T+357 ∧ q ∈ lags (S-T) ∧ v = scale (2,-2) (q/124) := by
  rw [interrupted hit]
  unfold NE SW lags
  constructor
  · rintro ⟨lo,h⟩
    refine ⟨lo,by omega,?_⟩
    rcases h with ⟨rfl,rfl,a,b⟩|⟨rfl,rfl,a,b⟩|⟨rfl,rfl,a,b⟩ <;>
      exact ⟨by simp [a,b],by decide⟩
  · rintro ⟨lo,hi,h,rfl⟩
    refine ⟨lo,?_⟩
    simp only [List.mem_append] at h
    rcases h with (h|h)|h
    · split at h <;> simp at h
      subst q
      exact .inl ⟨rfl,by decide,by omega,by omega⟩
    · split at h <;> simp at h
      subst q
      exact .inr (.inl ⟨rfl,by decide,by omega,by omega⟩)
    · split at h <;> simp at h
      subst q
      exact .inr (.inr ⟨rfl,by decide,by omega,by omega⟩)

def profile := (List.range 357).map fun i => (lags i).length

theorem totals : profile.sum = 406 ∧
    (profile.filter (· != 0)).length = 322 ∧ profile.count 2 = 84 := by decide +kernel

end AtlasFrontier.SwitchGuard.SwitchRecord
