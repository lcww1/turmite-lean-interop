import Continue.LLRRRRLRRLRLRLRR

/-! Negative checks at the frame enlargement, a block seam and the final state. -/
namespace AtlasFrontier.Continue.Tests
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Continue.LLRRRRLRRLRLRLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- An old tile cannot disappear, a new margin must be blank, and the
pose must agree before a prefix can be carried into the new rectangle. -/
theorem reject_transfer :
    let old := Reuse.LLRRRRLRRLRLRLRR.at32768
    let dropped := {at32768 with board := at32768.board.write 1 0}
    let painted := {at32768 with board := at32768.board.write 0 1}
    pad.check old dropped = false ∧ pad.check old painted = false ∧
    pad.check old {at32768 with heading := .north} = false ∧
    pad.check old {at32768 with cell := (0,0)} = false := by decide +kernel

/-- A previously empty margin tile is now occupied and unchanged over
the next interval. Another tile changes across that same interval. -/
theorem seam :
    at32768.board.lookup 14 = 0 ∧ at40960.board.lookup 14 ≠ 0 ∧
    at40960.board.lookup 14 = at41216.board.lookup 14 ∧
    at40960.board.lookup 6 ≠ at41216.board.lookup 6 := by decide +kernel

theorem reject_seam :
    let erased := {at41216 with board := at41216.board.write 14 0}
    let stale := {at41216 with board := at41216.board.write 6 (at40960.board.lookup 6)}
    MovingReplay.check grid (ant band) at40960 256 erased = false ∧
    MovingReplay.check grid (ant band) at40960 256 stale = false := by decide +kernel

theorem reject_final :
    MovingReplay.check grid (ant band) at65280 256 {at65536 with heading := .north} = false ∧
    MovingReplay.check grid (ant band) at65280 256 {at65536 with cell := (-2,-21)} = false :=
  by decide +kernel

theorem final_pose : at65536.cell = (-2,-22) ∧ at65536.heading = .south :=
  by decide +kernel

end AtlasFrontier.Continue.Tests
