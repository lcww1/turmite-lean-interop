module

public import Eleven.Rectangle
public import TurmiteInterop.GroupedVisits
public import Cohort.Primitive

@[expose] public section


/-! Exact checkpoints for four entrance tests on one and the same walk.
See PAIR259.md for the source of the parameters and the time convention. -/

namespace AtlasFrontier.Verified.LLLLLLRRRRR
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

def band : Zone := ⟨⟨1,-2,4,7⟩, 0xffeffe4, ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right],by decide⟩, (1,1)⟩
def first : Packed := ⟨(3,-2),.east,0x2020200020a0a00040206000400060000070100000104⟩
def last : Packed := ⟨(4,-1),.east,0x2020202020a0a04040d110a040b0607000704070002080100010104⟩
def window : Window := ⟨⟨-2,-2,10,10⟩,10⟩
abbrev grid := window.frame 4
abbrev track := TurmiteLean.Highways.orbit band.word

def at193 : Snapshot := ⟨(1,-2),.east,0x22220000002aa4200000316a4200003957a2000005a2a20000003422⟩
theorem seg193 : grid.Segment (ant band) initial at193 193 :=
  Frame.certify (by decide +kernel)

def at194 : Snapshot := ⟨(1,-1),.north,0x22220000002aa4200000316a4200003957a2000005a2a20000004422⟩
theorem seg194 : grid.Segment (ant band) initial at194 194 :=
  seg193.append (Frame.certify (n := 1) (by decide +kernel))

def at195 : Snapshot := ⟨(2,-1),.east,0x22220000002aa4200000316a4200003957a200000502a20000004422⟩
theorem seg195 : grid.Segment (ant band) initial at195 195 :=
  seg194.append (Frame.certify (n := 1) (by decide +kernel))

def at204 : Snapshot := ⟨(2,-2),.south,0x22220000002aa4200000426a4200004067a200000712a20000004422⟩
theorem seg204 : grid.Segment (ant band) initial at204 204 :=
  seg195.append (Frame.certify (n := 9) (by decide +kernel))

def at205 : Snapshot := ⟨(3,-2),.east,0x22220000002aa4200000426a4200004067a200000712a20000014422⟩
theorem seg205 : grid.Segment (ant band) initial at205 205 :=
  seg204.append (Frame.certify (n := 1) (by decide +kernel))

def at258 : Snapshot := ⟨(1,3),.south,0x22220000002a932000002a5a4200002637a4200004177a200001812a20000114422⟩
theorem seg258 : grid.Segment (ant band) initial at258 258 :=
  seg205.append (Frame.certify (n := 53) (by decide +kernel))

def at259 : Snapshot := ⟨(2,3),.east,0x22220000002a942000002a5a4200002637a4200004177a200001812a20000114422⟩
theorem seg259 : grid.Segment (ant band) initial at259 259 :=
  seg258.append (Frame.certify (n := 1) (by decide +kernel))

def at271 : Snapshot := ⟨(2,1),.west,0x22220000002aa4200000316a4200003947a4200005277a200001812a20000114422⟩
theorem seg271 : grid.Segment (ant band) initial at271 271 :=
  seg259.append (Frame.certify (n := 12) (by decide +kernel))

def at272 : Snapshot := ⟨(2,0),.south,0x22220000002aa4200000316a4200003957a4200005277a200001812a20000114422⟩
theorem seg272 : grid.Segment (ant band) initial at272 272 :=
  seg271.append (Frame.certify (n := 1) (by decide +kernel))

def at273 : Snapshot := ⟨(3,0),.east,0x22220000002aa4200000316a4200003957a4200005377a200001812a20000114422⟩
theorem seg273 : grid.Segment (ant band) initial at273 273 :=
  seg272.append (Frame.certify (n := 1) (by decide +kernel))

def at282 : Snapshot := ⟨(3,-1),.south,0x22220000002aa4200000426a4200004067a4200007477a200001812a20000114422⟩
theorem seg282 : grid.Segment (ant band) initial at282 282 :=
  seg273.append (Frame.certify (n := 9) (by decide +kernel))

def at283 : Snapshot := ⟨(4,-1),.east,0x22220000002aa4200000426a4200004067a4200007477a200002812a20000114422⟩
theorem seg283 : grid.Segment (ant band) initial at283 283 :=
  seg282.append (Frame.certify (n := 1) (by decide +kernel))

def at428 : Snapshot := ⟨(4,2),.south,0x22220000002aa4200000316a4200003957a4200005277a4200018477a4200128477a200012812a20000114422⟩
theorem seg428 : grid.Segment (ant band) initial at428 428 :=
  seg283.append (Frame.certify (n := 145) (by decide +kernel))

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

theorem evidence : Evidence band first last 78 1 true := by
  have ok : band.replay 78 first = some last := by decide +kernel
  refine ⟨?_,ok,by decide +kernel,
    Grouped.sound (key := (0, -5)) (by decide +kernel),by decide +kernel⟩
  intro s hit
  exact Zone.certify (Zone.leg ok) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hit

theorem cutoff : window.finished band = true := by decide +kernel
theorem match_panel : window.matchesPanel 4 band first at205 = true := by decide +kernel

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 205) :=
  Window.replay_entry seg205 cutoff match_panel

theorem classified : Classified band blank 205 78 1 true :=
  evidence.of_replay seg205 cutoff match_panel

theorem result : Flexible band blank 78 := classified.outcome

namespace At259

def band : Zone := {AtlasFrontier.Verified.LLLLLLRRRRR.band with frame := ⟨2,-1,4,7⟩, mask := 0xfffffff}
def first : Packed := ⟨(2,3),.east,0x2020200020a0900020a05000206030000040100000108⟩
def last : Packed := ⟨(3,4),.east,0x2020202020a0904020a100a02060e0700040c070001080400010208⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 259) :=
  Window.replay_entry (b := band) (a := first) seg259
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 259 78 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end At259

namespace Margin

def band : Zone := {AtlasFrontier.Verified.LLLLLLRRRRR.band with frame := ⟨2,-1,5,8⟩, mask := 0xffffffffff}
def first : Packed := ⟨(2,3),.east,0x202020000020a090000020a05000002060300000004010000000108⟩
def last : Packed := ⟨(3,4),.east,0x202020200020a090400020a100a0002060e070000040c0700000108040000010208⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 259) :=
  Window.replay_entry (b := band) (a := first) seg259
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 259 78 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Margin

namespace At428

def band : Zone := {AtlasFrontier.Verified.LLLLLLRRRRR.band with frame := ⟨4,1,4,7⟩, mask := 0xfffffff}
def first : Packed := ⟨(4,2),.south,0x2020200020a0a00030106000309050000050200000108⟩
def last : Packed := ⟨(5,3),.south,0x2020202020a0a04030c110a0309050700050d070001080400010208⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 428) :=
  Window.replay_entry (b := band) (a := first) seg428
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 428 78 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end At428

end AtlasFrontier.Verified.LLLLLLRRRRR
