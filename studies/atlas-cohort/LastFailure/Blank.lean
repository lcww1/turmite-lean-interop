import LastFailure.Replay
import LastFailure.Data

/-! A primitive blank example with two separated gaps. The computation
starts from the exact two-bit tape at 256241, with the preceding moves
verified by LastFailure.Replay. -/
namespace AtlasFrontier.LastFailure.LLRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def search : Panel := ⟨-48,48,34,24⟩

theorem conflicts : Inventory band.word 256241 384 (4,4) broad sites := by
  have same : inventory grid at256241 at256625 broad search (4,4) = sites := by
    decide +kernel
  rw [← same]
  apply inventory_sound seg256241 seg256625 (by decide)
  rintro z ⟨x,k,h,rfl⟩ inside
  simp only [Panel.Inside,Frame.Inside,search,broad,grid,window,Window.frame,shift] at *
  omega

def path := (trace band grid 384 at256241).getD []

theorem walk : Path band.word 256241 384 path :=
  trace_sound seg256241 (by decide +kernel)

private theorem side_inj {x y : Side} (e : PowerTransfer.side x = PowerTransfer.side y) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem translation : Translation.Events band.word (4,4) 384 256241 := by
  apply events (by decide) (by decide) walk conflicts
  · obtain ⟨x,h,_⟩ := Comparison.state_at seg256241
    obtain ⟨y,k,_⟩ := Comparison.state_at seg256625
    change (track 256625).cell = _ ∧ (track 256625).heading = _
    exact ⟨by rw [x,y]; decide +kernel,side_inj (by rw [h,k];decide +kernel)⟩
  · decide +kernel

theorem schedule : Correct band.word 256241 384 (4,4) rows := by
  apply Correct.regroup (before := compile (4,4) sites plan)
  · exact sound translation (by decide) (by decide) conflicts walk plan
      (by decide +kernel) (by decide +kernel)
  · decide +kernel

theorem exact_last : lastFailed 256241 384 rows = some 256853 := by decide +kernel

theorem permanent : ∀ S, 256854 ≤ S → Good band.word S 384 (4,4) := by
  intro S h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 256241 ≤ S by omega)
  exact (schedule.permanent 613).mpr (by decide +kernel) i (by omega)

attribute [local irreducible] orbit

theorem starts (S : Nat) :
    Good band.word S 384 (4,4) ↔
      (256284 ≤ S ∧ S ≤ 256317) ∨ (256470 ≤ S ∧ S ≤ 256701) ∨ 256854 ≤ S := by
  by_cases early : S ≤ 256240
  · have no : ¬ Good band.word S 384 (4,4) := by
      rintro ⟨U,r⟩
      have eq : (track 256624).heading = (track 256240).heading :=
        congrArg Reading.heading (r.readings _ early)
      have h := congrArg PowerTransfer.side eq
      rw [(Comparison.state_at seg256624).2.1,(Comparison.state_at seg256240).2.1] at h
      exact (by decide +kernel : at256624.heading ≠ at256240.heading) h
    exact iff_of_false no (by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 256241 ≤ S by omega)
  rw [schedule.query]
  simp [accepts,rows]
  omega

end AtlasFrontier.LastFailure.LLRL
