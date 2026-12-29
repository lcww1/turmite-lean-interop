import Moving.LR
import Moving.LLLLLLRRLRL
import Moving.LLRRRRLRRLRLRLRR

/-! Crossing both tile boundaries and revisiting the departing tile. -/
namespace AtlasFrontier.Moving.Tests
open TurmiteInterop TurmiteInterop.SparseReplay
open AtlasFrontier.Verified.LR (band)
set_option autoImplicit false

def box : Replay.Frame := ⟨-16,-16,32,32,1⟩

/-- On step five LR reads the old mark at (0,0) and turns east.
The other three tiles retain their marks. -/
def others : Board :=
  ((Board.empty.write 0 (1 <<< 255)).write 1 (1 <<< 240)).write 2 (1 <<< 15)

def afterFive : Snapshot := ⟨(1,0),.east,others⟩

theorem revisit :
    MovingReplay.run box (ant band) 4 initial = some ⟨(0,0),.north,others.write 3 1⟩ ∧
    MovingReplay.run box (ant band) 5 initial = some afterFive := by decide +kernel

theorem reject_corruption :
    MovingReplay.check box (ant band) initial 5 {afterFive with board := others.write 0 0} = false ∧
    MovingReplay.check box (ant band) initial 5 {afterFive with heading := .west} = false ∧
    MovingReplay.check box (ant band) initial 5 {afterFive with cell := (0,0)} = false ∧
    MovingReplay.check box (ant band) initial 4 afterFive = false := by decide +kernel

theorem edge_and_overflow :
    let f : Replay.Frame := ⟨0,0,1,1,1⟩
    MovingReplay.run f (ant band) 1 initial = some ⟨(-1,0),.west,.node 1 .empty .empty⟩ ∧
    MovingReplay.run f (ant band) 2 initial = none ∧
    MovingReplay.run {f with bits := 0} (ant band) 1 initial = none := by decide +kernel

end AtlasFrontier.Moving.Tests
