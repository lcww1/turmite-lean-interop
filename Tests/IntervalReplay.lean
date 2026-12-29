module

public import TurmiteInterop.IntervalReplay

/-! One 256-move interval with six hits. Each source contains just its
small footprint. No intermediate state of the full walk is supplied. -/
@[expose] public section
namespace TurmiteInterop.Tests.Interval
open SparseReplay IntervalReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def rule : Word := ⟨[.left,.left,.left,.right],by decide⟩
def grid : Replay.Frame := ⟨-7,-10,11,12,2⟩

/-- At move 1 the source has one painted site. Its translated targets
at moves 15 and 29 have different phases but the same eight turns. -/
def tileA : Replay.Frame := ⟨-1,-1,2,2,2⟩
def startA : Snapshot := ⟨(-1,0),.west,.node 0x400000000 .empty .empty⟩
def endA : Snapshot := ⟨(-1,0),.west,.node 0xe0000000a .empty .empty⟩
def visits : List TurnReplay.Entry := [((-1,0),2),((-1,-1),2),((0,-1),2),((0,0),2)]

theorem turn : TurnReplay.Certificate rule
    (SparseReplay.decode tileA startA) (SparseReplay.decode tileA endA) 8 visits :=
  TurnReplay.source (by decide +kernel)

/-- Five sites suffice for the source at 55 and four translated hits. -/
def tileB : Replay.Frame := ⟨1,-3,2,3,2⟩
def startB : Snapshot := ⟨(2,-1),.west,.node 0x80000000c00000000 .empty .empty⟩
def endB : Snapshot := ⟨(2,-3),.east,.node 0xc0000000600000006 .empty .empty⟩
def area : List Cell := [(2,-1),(2,-2),(1,-2),(1,-3),(2,-3)]

theorem block : LocalReplay.Certificate rule
    (SparseReplay.decode tileB startB) (SparseReplay.decode tileB endB) 8 area :=
  LocalReplay.source (by decide +kernel)

def parts : List (Part rule) :=
  [.direct 1,.turnSeed turn,.direct 6,.turnHit (1,1) turn,.direct 6,.turnHit (2,0) turn,
   .direct 18,.seed block,.direct 18,.exactHit (-1,-1) block,.direct 44,
   .exactHit (-3,-3) block,.direct 44,.exactHit (-5,-5) block,.direct 44,
   .exactHit (-7,-7) block,.direct 11]

def finish : Snapshot := ⟨(-6,-8),.north,
  .node 0x3c000000c30000030b00000306000000c1800000306000000c1800000306000000c180000033d000000f50000003c .empty .empty⟩

theorem mixed : Segment grid rule initial finish 256 :=
  IntervalReplay.certify (parts := parts) (by decide +kernel)

theorem direct : Segment grid rule initial finish 256 :=
  MovingReplay.certify (by decide +kernel)

theorem counts :
    duration parts = 256 ∧ seeded parts = 2 ∧ hits parts = 6 ∧ reused parts = 48 :=
  by decide +kernel

theorem reject_output :
    IntervalReplay.check grid rule initial 255 finish parts = false ∧
    IntervalReplay.check grid rule initial 256 {finish with heading := .west} parts = false ∧
    IntervalReplay.check grid rule initial 256 {finish with board := .empty} parts = false :=
  by decide +kernel

/-- Changing the displacement or requiring phase equality at the first
turn-only hit causes failure before any endpoint comparison. -/
theorem reject_hit :
    IntervalReplay.run grid rule initial
      [.direct 1,.turnSeed turn,.direct 6,.turnHit (1,2) turn] = none ∧
    IntervalReplay.run grid rule initial
      [.direct 1,.turnSeed turn,.direct 6,.exactHit (1,1) turn.base] = none ∧
    IntervalReplay.run grid rule initial [.direct 1,.turnHit (0,0) turn] = none ∧
    IntervalReplay.run tileB rule startB [.exactHit (0,0) block] = none :=
  by decide +kernel

/-- Even when the required turns agree, a seed must match every listed
starting phase exactly, including one that differs by a single phase. -/
theorem reject_seed :
    let changed := { startA with board := put tileA startA.board (0,-1) 1 }
    TurnReplay.agrees rule 0 1 2 = true ∧
    IntervalReplay.run tileA rule changed [.turnSeed turn] = none ∧
    IntervalReplay.run tileA rule changed [.seed turn.base] = none :=
  by decide +kernel

end TurmiteInterop.Tests.Interval
