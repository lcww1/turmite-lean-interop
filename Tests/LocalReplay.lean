module

public import TurmiteInterop.LocalReplay

/-! A translated hit crossing a tile boundary, plus failure and edge cases. -/
@[expose] public section
namespace TurmiteInterop.Tests.Local
open SparseReplay LocalReplay
set_option autoImplicit false

def lr : Word := ⟨[.left,.right],by decide⟩
def src : Replay.Frame := ⟨-1,0,2,1,1⟩
def done : Snapshot := ⟨(-1,-1),.south,.node 3 .empty .empty⟩
def area : List Cell := [(0,0),(-1,0)]

/-- The source lands outside its frame. Neither the source nor the target
must read the phase there during these two moves. -/
theorem checked : sourceCheck src lr initial 2 done area = true := by decide +kernel

theorem original : Segment src lr initial done 2 := sourceSegment checked

theorem block : Certificate lr (SparseReplay.decode src initial)
    (SparseReplay.decode src done) 2 area := source checked

/-- The target has a painted landing and a second unrelated painted cell.
The two writes are on opposite sides of a tile boundary. -/
def frame : Replay.Frame := ⟨0,-1,17,2,1⟩
def start : Snapshot := ⟨(16,0),.north,.node 32769 .empty .empty⟩
def finish : Snapshot := ⟨(15,-1),.south,.node 2147516417 (.node 65536 .empty .empty) .empty⟩

theorem translated : Segment frame lr start finish 2 :=
  LocalReplay.certify (v := (16,0)) block (by decide +kernel)

theorem inherited :
    ink lr (SparseReplay.decode frame start) 2 (15,-1) = 1 ∧
    ink lr (SparseReplay.decode frame start) 2 (0,-1) = 1 := by
  unfold ink
  rw [translated.destination]
  decide +kernel

/-- The negative x coordinate in the second test would alias slot zero
if the mask accepted sites outside the source frame. -/
theorem bad_source :
    sourceCheck src lr initial 2 done [(0,0)] = false ∧
    sourceCheck src lr initial 2 done [(0,0),(-2,0)] = false ∧
    sourceCheck src lr initial 2 {done with heading := .west} area = false ∧
    sourceCheck src lr initial 3 done (done.cell :: area) = false := by decide +kernel

def hit := LocalReplay.check frame (SparseReplay.decode src initial)
  (SparseReplay.decode src done) area (16,0)

theorem bad_target :
    hit {start with heading := .west} finish = false ∧
    hit {start with cell := (15,0)} finish = false ∧
    hit {start with board := start.board.write 1 65536} finish = false ∧
    hit start {finish with heading := .north} = false ∧
    hit start {finish with board := finish.board.write 1 0} = false ∧
    hit start {finish with board := finish.board.write 0 2147516416} = false := by
  decide +kernel

/-- Even fresh phases of zero cannot excuse an out-of-frame target write. -/
theorem target_bounds :
    let g : Replay.Frame := ⟨0,0,1,1,1⟩
    let t := SparseReplay.decode src done
    let d := LocalReplay.replace g t area (0,0) initial
    LocalReplay.check g (SparseReplay.decode src initial)
      t area (0,0) initial d = false := by decide +kernel

/-- A correct one-move source write of phase two overflows a one-bit
target. The truncated substitute must fail even with the right pose. -/
theorem target_width :
    let llr : Word := ⟨[.left,.left,.right],by decide⟩
    let f : Replay.Frame := ⟨0,0,1,1,2⟩
    let g : Replay.Frame := ⟨0,0,1,1,1⟩
    let a : Snapshot := ⟨(0,0),.north,.node 1 .empty .empty⟩
    let b : Snapshot := ⟨(-1,0),.west,.node 2 .empty .empty⟩
    sourceCheck f llr a 1 b [(0,0)] = true ∧
    LocalReplay.check g (SparseReplay.decode f a) (SparseReplay.decode f b) [(0,0)]
      (0,0) a b = false := by decide +kernel

/-- Equal turns do not suffice to reuse the endpoint phases. The initial
phases zero and one both turn left under LLR, but their writes differ. -/
theorem equal_turn :
    let llr : Word := ⟨[.left,.left,.right],by decide⟩
    let f : Replay.Frame := ⟨0,0,1,1,2⟩
    let a : Snapshot := ⟨(0,0),.north,.node 1 .empty .empty⟩
    let b : Snapshot := ⟨(-1,0),.west,.node 2 .empty .empty⟩
    sourceCheck f llr a 1 b [(0,0)] = true ∧
    LocalReplay.check f (SparseReplay.decode f a) (SparseReplay.decode f b) [(0,0)]
      (0,0) initial b = false := by decide +kernel

/-- A site departed twice can appear just once. A fifth turn at the
origin clears it. The last landing lies outside both frames. -/
theorem revisit : Segment ⟨3,3,2,2,1⟩ lr ⟨(4,4),.north,.empty⟩
    ⟨(5,4),.east,.node 65539 .empty .empty⟩ 5 := by
  have ok : sourceCheck ⟨-1,-1,2,2,1⟩ lr initial 5
      ⟨(1,0),.east,.node 65539 .empty .empty⟩ [(0,0),(-1,0),(-1,-1),(0,-1)] = true :=
    by decide +kernel
  exact LocalReplay.certify (v := (4,4)) (source ok) (by decide +kernel)

/-- Duplicate entries are harmless. -/
theorem duplicate : Segment frame lr start finish 2 := by
  have ok : sourceCheck src lr initial 2 done ((0,0)::area) = true := by decide +kernel
  exact LocalReplay.certify (v := (16,0)) (source ok) (by decide +kernel)

theorem empty : Segment frame lr start start 0 := by
  have ok : sourceCheck src lr initial 0 initial [] = true := by decide +kernel
  exact LocalReplay.certify (v := (16,0)) (source ok) (by decide +kernel)

end TurmiteInterop.Tests.Local
