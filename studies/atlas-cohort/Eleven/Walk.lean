import Eleven.Rectangle
import TurmiteInterop.GroupedVisits
import Cohort.Primitive

/-! Exact checkpoints for three entrance tests on one and the same walk.
See ELEVEN.md for the source of the parameters and the time convention. -/

namespace AtlasFrontier.Verified.LLLLLLLLRRR
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

def band : Zone := ⟨⟨1,-1,5,7⟩, 0x7fffffffe, ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right],by decide⟩, (2,2)⟩
def first : Packed := ⟨(2,-1),.east,0x101010000010a0a000001000800000109080000000700⟩
def last : Packed := ⟨(4,1),.east,0x101010100010a0a0201010b130a02010913140a000711090900000811090000000800⟩
def window : Window := ⟨⟨-2,-2,14,14⟩,6⟩
abbrev grid := window.frame 4
abbrev track := TurmiteLean.Highways.orbit band.word

def at177 : Snapshot := ⟨(1,-2),.east,0x111100000000001aa21000000000108a21000000001989a10000000007a1a100000000001211⟩
theorem seg177 : grid.Segment (ant band) initial at177 177 :=
  Frame.certify (by decide +kernel)

def at178 : Snapshot := ⟨(1,-1),.north,0x111100000000001aa21000000000108a21000000001989a10000000007a1a100000000002211⟩
theorem seg178 : grid.Segment (ant band) initial at178 178 :=
  seg177.append (Frame.certify (n := 1) (by decide +kernel))

def at179 : Snapshot := ⟨(2,-1),.east,0x111100000000001aa21000000000108a21000000001989a1000000000701a100000000002211⟩
theorem seg179 : grid.Segment (ant band) initial at179 179 :=
  seg178.append (Frame.certify (n := 1) (by decide +kernel))

def at180 : Snapshot := ⟨(2,0),.north,0x111100000000001aa21000000000108a21000000001989a1000000000801a100000000002211⟩
theorem seg180 : grid.Segment (ant band) initial at180 180 :=
  seg179.append (Frame.certify (n := 1) (by decide +kernel))

def at182 : Snapshot := ⟨(3,1),.north,0x111100000000001aa21000000000108a21000000002a89a1000000000801a100000000002211⟩
theorem seg182 : grid.Segment (ant band) initial at182 182 :=
  seg180.append (Frame.certify (n := 2) (by decide +kernel))

def at185 : Snapshot := ⟨(1,0),.west,0x111100000000001aa21000000000218a21000000002089a1000000000801a100000000002211⟩
theorem seg185 : grid.Segment (ant band) initial at185 185 :=
  seg182.append (Frame.certify (n := 3) (by decide +kernel))

def at333 : Snapshot := ⟨(3,2),.west,0x111100000000001aa21000000000108a21000000001979a21000000007599a21000000008699a1000000000801a100000000002211⟩
theorem seg333 : grid.Segment (ant band) initial at333 333 :=
  seg185.append (Frame.certify (n := 148) (by decide +kernel))

def at334 : Snapshot := ⟨(3,1),.south,0x111100000000001aa21000000000108a21000000001989a21000000007599a21000000008699a1000000000801a100000000002211⟩
theorem seg334 : grid.Segment (ant band) initial at334 334 :=
  seg333.append (Frame.certify (n := 1) (by decide +kernel))

def at335 : Snapshot := ⟨(4,1),.east,0x111100000000001aa21000000000108a21000000001989a21000000007699a21000000008699a1000000000801a100000000002211⟩
theorem seg335 : grid.Segment (ant band) initial at335 335 :=
  seg334.append (Frame.certify (n := 1) (by decide +kernel))

def at491 : Snapshot := ⟨(6,3),.east,0x111100000000001aa21000000000108a21000000001989a21000000007699a21000000008699a21000000008699a21000000008699a1000000000801a100000000002211⟩
theorem seg491 : grid.Segment (ant band) initial at491 491 :=
  seg335.append (Frame.certify (n := 156) (by decide +kernel))

def at646 : Snapshot := ⟨(7,5),.south,0x111100000000001aa21000000000108a21000000001989a21000000007599a21000000008699a21000000008699a21000000008699a21000000008699a21000000008699a1000000000801a100000000002211⟩
theorem seg646 : grid.Segment (ant band) initial at646 646 :=
  seg491.append (Frame.certify (n := 155) (by decide +kernel))

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

theorem evidence : Evidence band first last 156 1 true := by
  have ok : band.replay 156 first = some last := by decide +kernel
  refine ⟨?_,ok,by decide +kernel,
    Grouped.sound (key := (1, 4)) (by decide +kernel),by decide +kernel⟩
  intro s hit
  exact Zone.certify (Zone.leg ok) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hit

theorem cutoff : window.finished band = true := by decide +kernel
theorem match_panel : window.matchesPanel 4 band first at179 = true := by decide +kernel

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 179) :=
  Window.replay_entry seg179 cutoff match_panel

theorem classified : Classified band blank 179 156 1 true :=
  evidence.of_replay seg179 cutoff match_panel

theorem result : Flexible band blank 156 := classified.outcome

namespace At180

def band : Zone := ⟨⟨1,0,5,6⟩, 0x3fffffff, ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right],by decide⟩, (2,2)⟩
def first : Packed := ⟨(2,0),.north,0x101010000010a0a00000100080000010908⟩
def last : Packed := ⟨(4,2),.north,0x101010100010a0a0201010b130a02010913140a00081109090000081109⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 180) :=
  Window.replay_entry (b := band) (a := first) seg180
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 180 156 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end At180

namespace At646

def band : Zone := ⟨⟨7,5,5,7⟩, 0x7ffffffff, ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right],by decide⟩, (2,2)⟩
def first : Packed := ⟨(7,5),.south,0x101010000010a0a000001000800000109080000000705⟩
def last : Packed := ⟨(9,7),.south,0x101010100010a0a0201010b130a02010913140a000710090900000811090000000806⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 646) :=
  Window.replay_entry (b := band) (a := first) seg646
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 646 156 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end At646

end AtlasFrontier.Verified.LLLLLLLLRRR
