import SwitchGuard.Repacked
import SwitchGuard.FourthData

/-! Start the long middle in a narrower frame, preserving the first
four million moves. Check both the old data and every dropped tile. -/
namespace AtlasFrontier.SwitchGuard
open TurmiteInterop TurmiteInterop.SparseReplay
open Fourth (at4194304)
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem equal_tiles : ∀ k ∈ List.range (71*76),
    at4194304.board.lookup k =
      if k%71 < 69 then Repacked.proposed.board.lookup (index k) else 0 := by
  decide +kernel

theorem repacked : decode grid at4194304 = decode thin Repacked.proposed := by
  have field : SparseReplay.read grid at4194304.board =
      SparseReplay.read thin Repacked.proposed.board := by
    funext z
    unfold SparseReplay.read
    by_cases h : grid.Inside z
    · obtain ⟨fit,eq⟩ := address z h
      have mem : tile grid z ∈ List.range (71*76) := by
        simp only [grid,Replay.Frame.Inside,tile,List.mem_range] at *
        omega
      rw [ite_eq_left h,equal_tiles _ mem,eq]
      by_cases lt : thin.Inside z
      · rw [ite_eq_left lt,ite_eq_left (fit.mp lt)]
        rfl
      · rw [ite_eq_right lt,ite_eq_right (mt fit.mpr lt)]
        simp [Replay.Frame.digit]
    · have no : ¬ thin.Inside z := by
        simp only [thin,grid,Replay.Frame.Inside] at *
        omega
      rw [ite_eq_right h,ite_eq_right no]
  unfold SparseReplay.decode
  rw [field]
  rfl

end AtlasFrontier.SwitchGuard
