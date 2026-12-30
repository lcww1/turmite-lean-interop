import FinalR.Onset
import TurmiteInterop.GroupedVisits
import Cohort.Primitive

/-! Blank replay and two panel tests for LLR. See FINAL-R.md. -/

namespace AtlasFrontier.FinalR.LLR
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

def band : Zone := ⟨⟨0,-4,3,4⟩, 0xfff, ⟨[.left,.left,.right],by decide⟩, (-1,-1)⟩
def first : Packed := ⟨(2,-1),.west,0x10100020000000000000000⟩
def last : Packed := ⟨(1,-2),.west,0x30301060401020200000000⟩
def window : Window := ⟨⟨-2,-4,6,6⟩,5⟩
abbrev grid := window.frame 4
abbrev track := TurmiteLean.Highways.orbit band.word

def at37 : Snapshot := ⟨(3,-2),.east,0x2200020020111020120000000000000000⟩
theorem seg37 : grid.Segment (ant band) initial at37 37 :=
  Frame.certify (by decide +kernel)

def at38 : Snapshot := ⟨(3,-1),.north,0x2200020020111020220000000000000000⟩
theorem seg38 : grid.Segment (ant band) initial at38 38 :=
  seg37.append (Frame.certify (n := 1) (by decide +kernel))

def at39 : Snapshot := ⟨(2,-1),.west,0x2200020020211020220000000000000000⟩
theorem seg39 : grid.Segment (ant band) initial at39 39 :=
  seg38.append (Frame.certify (n := 1) (by decide +kernel))

def at55 : Snapshot := ⟨(2,-1),.east,0x2200020020220120221100022000000000⟩
theorem seg55 : grid.Segment (ant band) initial at55 55 :=
  seg39.append (Frame.certify (n := 16) (by decide +kernel))

def at56 : Snapshot := ⟨(2,-2),.south,0x2200020020200120221100022000000000⟩
theorem seg56 : grid.Segment (ant band) initial at56 56 :=
  seg55.append (Frame.certify (n := 1) (by decide +kernel))

def at57 : Snapshot := ⟨(1,-2),.west,0x2200020020200120201100022000000000⟩
theorem seg57 : grid.Segment (ant band) initial at57 57 :=
  seg56.append (Frame.certify (n := 1) (by decide +kernel))

def at69 : Snapshot := ⟨(-1,-2),.west,0x2200020020200120202200022000002200⟩
theorem seg69 : grid.Segment (ant band) initial at69 69 :=
  seg57.append (Frame.certify (n := 12) (by decide +kernel))

def at74 : Snapshot := ⟨(1,-3),.south,0x2200020020200120200010022110002200⟩
theorem seg74 : grid.Segment (ant band) initial at74 74 :=
  seg69.append (Frame.certify (n := 5) (by decide +kernel))

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

theorem evidence : Evidence band first last 18 1 true := by
  have ok : band.replay 18 first = some last := by decide +kernel
  refine ⟨?_,ok,by decide +kernel,
    Grouped.sound (key := (0, -1)) (by decide +kernel),by decide +kernel⟩
  intro s hit
  exact Zone.certify (Zone.leg ok) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hit

theorem cutoff : window.finished band = true := by decide +kernel
theorem match_panel : window.matchesPanel 4 band first at39 = true := by decide +kernel

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 39) :=
  Window.replay_entry seg39 cutoff match_panel

theorem classified : Classified band blank 39 18 1 true :=
  evidence.of_replay seg39 cutoff match_panel

theorem result : Flexible band blank 18 := classified.outcome

theorem first_box : Rectangle band.word 39 18 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

namespace Full

def band : Zone := {AtlasFrontier.FinalR.LLR.band with frame := ⟨-2,-4,5,3⟩, mask := 0x7fff}
def first : Packed := ⟨(2,-2),.south,0x20101000002020000000000000000⟩
def last : Packed := ⟨(1,-3),.south,0x30303010002050401000002020000⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 56) :=
  Window.replay_entry (b := band) (a := first) seg56
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 56 18 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Full

end AtlasFrontier.FinalR.LLR
