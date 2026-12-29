import Sparse.LR
import Sparse.LLLLLLRRLRL

/-! Adversarial and positive tests for complete tiled certificates. -/
namespace AtlasFrontier.Sparse
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

namespace LLLLLLRRLRL
open AtlasFrontier.Verified.LLLLLLRRLRL (band grid)

/-- Flip the low bit at the south-west corner, away from the head. An
incorrect heading, length or duplicated checkpoint also breaks the proof. -/
theorem reject_modified_checkpoint :
    let bad := at64.board.write 0 (at64.board.lookup 0 ^^^ 1)
    at64.cell ≠ (grid.west, grid.south) ∧
    check grid (ant band) initial 64 {at64 with board := bad} = false ∧
    check grid (ant band) initial 64 {at64 with heading := .west} = false ∧
    check grid (ant band) initial 63 at64 = false ∧
    chain grid (ant band) initial [(64,at64),(64,at64)] = none := by decide +kernel

theorem complete_chain :
    chain grid (ant band) initial [(64,at64),(64,at128),(49,at177)] = some (177,at177) :=
  by decide +kernel

end LLLLLLRRLRL

namespace LR
open AtlasFrontier.Verified.LR (band grid)

/-- The LR frame has partial tiles. A missing tile and even a redundant
zero subtree at a zero-step checkpoint fail the structural comparison. -/
theorem reject_tile :
    at256.board.lookup 6 ≠ 0 ∧
    check grid (ant band) initial 256 {at256 with board := at256.board.write 6 0} = false ∧
    check grid (ant band) initial 0 {initial with board := .node 0 .empty .empty} = false :=
  by decide +kernel

theorem reject_overflow :
    let f : Replay.Frame := ⟨0,0,1,1,1⟩
    run f (ant band) 1 initial = some ⟨(-1,0),.west,.node 1 .empty .empty⟩ ∧
    run f (ant band) 2 initial = none ∧
    run {f with bits := 0} (ant band) 1 initial = none := by decide +kernel

end LR
end AtlasFrontier.Sparse
