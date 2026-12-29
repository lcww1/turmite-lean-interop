import Reuse.LLRRRRLRRLRLRLRR

/-! The continuation checks the whole previous board, even for tiles
whose values can be shared between checkpoints. -/
namespace AtlasFrontier.Reuse.Tests
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open AtlasFrontier.Reuse.LLRRRRLRRLRLRLRR (grid at16384 at16640)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- The first continuation segment preserves a nonempty inherited tile
and changes another packed value. -/
theorem inherited_and_changed :
    at16384.board.lookup 8 ≠ 0 ∧
    at16640.board.lookup 8 = at16384.board.lookup 8 ∧
    at16640.board.lookup 0 ≠ at16384.board.lookup 0 := by decide +kernel

/-- Erasing an unchanged tile or restoring a stale changed tile fails
even though the final pose is correct. -/
theorem reject_modified_tiles :
    let erased := {at16640 with board := at16640.board.write 8 0}
    let stale := {at16640 with board := at16640.board.write 0 (at16384.board.lookup 0)}
    MovingReplay.check grid (ant band) at16384 256 erased = false ∧
    MovingReplay.check grid (ant band) at16384 256 stale = false := by decide +kernel

theorem reject_pose :
    let moved := {at16640 with cell := (0,0)}
    let rotated := {at16640 with heading := .west}
    MovingReplay.check grid (ant band) at16384 256 moved = false ∧
    MovingReplay.check grid (ant band) at16384 256 rotated = false := by decide +kernel

end AtlasFrontier.Reuse.Tests
