import Patch.LLRRRRLRRLRLRLRR

/-! An LR mark under the head disappears on the first move.
The remote tile must retain both its marks. -/
namespace AtlasFrontier.Patch.Tests
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

def box : Replay.Frame := ⟨0,0,32,16,1⟩
def rule : Word := ⟨[.left,.right],by decide⟩
def marked : Snapshot := ⟨(0,0),.north,(Board.empty.write 0 1).write 1 3⟩
def erase : PatchReplay.Patch := ⟨(1,0),.east,[(0,0)]⟩

theorem deletion : PatchReplay.check box rule marked 1 erase = true ∧
    PatchReplay.apply marked erase = ⟨(1,0),.east,Board.empty.write 1 3⟩ := by
  decide +kernel

/-- Preserve every site belonging to a tile other than the erased one. -/
theorem preserved (z : Cell) (other : tile box z ≠ 0) :
    ink rule (decode box marked) 1 z = (decode box marked).symbols z := by
  exact PatchReplay.ink_unlisted deletion.1 z (by simpa [erase] using other)

/-- Both changes pass the format check. One erases a remote tile and
the other reuses the patch on a board with an extra mark in tile zero. -/
theorem reject_off_path_and_stale :
    let remote := {erase with writes := [(0,0),(1,0)]}
    let stale := {marked with board := marked.board.write 0 3}
    PatchReplay.valid marked remote = true ∧ PatchReplay.valid stale erase = true ∧
    PatchReplay.check box rule marked 1 remote = false ∧
    PatchReplay.check box rule stale 1 erase = false := by decide +kernel

/-- Repetition and redundant writes fail even if they would yield the
same endpoint. An empty patch remains legal for an unchanged board. -/
theorem reject_redundancy :
    let duplicate := {erase with writes := [(0,0),(0,0)]}
    let redundant := {erase with writes := [(0,0),(1,3)]}
    PatchReplay.apply marked duplicate = PatchReplay.apply marked erase ∧
    PatchReplay.apply marked redundant = PatchReplay.apply marked erase ∧
    PatchReplay.check box rule marked 1 duplicate = false ∧
    PatchReplay.check box rule marked 1 redundant = false ∧
    PatchReplay.valid marked {erase with writes := [(1,0),(0,0)]} = false ∧
    PatchReplay.check box rule marked 0 ⟨(0,0),.north,[]⟩ = true := by decide +kernel

theorem reject_omission_and_pose :
    PatchReplay.check box rule marked 1 {erase with writes := []} = false ∧
    PatchReplay.check box rule marked 1 {erase with cell := (1,1)} = false ∧
    PatchReplay.check box rule marked 1 {erase with heading := .west} = false ∧
    PatchReplay.check box rule marked 0 erase = false := by decide +kernel

end AtlasFrontier.Patch.Tests
