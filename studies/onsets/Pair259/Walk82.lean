module

public import Eleven.Rectangle
public import TurmiteInterop.GroupedVisits
public import Cohort.Primitive

@[expose] public section


/-! Exact checkpoints for four entrance tests on one and the same walk.
See PAIR259.md for the source of the parameters and the time convention. -/

namespace AtlasFrontier.Verified.LLLLLLRLRLR
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

def band : Zone := ⟨⟨1,-2,4,7⟩, 0xffeffe4, ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.right],by decide⟩, (1,1)⟩
def first : Packed := ⟨(3,-2),.east,0x2020200020a0a00040206000400060001080100010204⟩
def last : Packed := ⟨(4,-1),.east,0x2020202020a0a04040d110a040b0607010804070104090100020204⟩
def window : Window := ⟨⟨-2,-2,10,10⟩,10⟩
abbrev grid := window.frame 4
abbrev track := TurmiteLean.Highways.orbit band.word

def at189 : Snapshot := ⟨(1,-2),.east,0x22220000002aa4200000206a4200002857a2000005a2a20000003422⟩
theorem seg189 : grid.Segment (ant band) initial at189 189 :=
  Frame.certify (by decide +kernel)

def at190 : Snapshot := ⟨(1,-1),.north,0x22220000002aa4200000206a4200002857a2000005a2a20000004422⟩
theorem seg190 : grid.Segment (ant band) initial at190 190 :=
  seg189.append (Frame.certify (n := 1) (by decide +kernel))

def at191 : Snapshot := ⟨(2,-1),.east,0x22220000002aa4200000206a4200002857a200000502a20000004422⟩
theorem seg191 : grid.Segment (ant band) initial at191 191 :=
  seg190.append (Frame.certify (n := 1) (by decide +kernel))

def at208 : Snapshot := ⟨(2,-2),.south,0x22220000002aa4200000426a4200004067a200001812a20000114422⟩
theorem seg208 : grid.Segment (ant band) initial at208 208 :=
  seg191.append (Frame.certify (n := 17) (by decide +kernel))

def at209 : Snapshot := ⟨(3,-2),.east,0x22220000002aa4200000426a4200004067a200001812a20000124422⟩
theorem seg209 : grid.Segment (ant band) initial at209 209 :=
  seg208.append (Frame.certify (n := 1) (by decide +kernel))

def at258 : Snapshot := ⟨(1,3),.south,0x22220000002983200000294a4200002637a4200004177a200002912a20000224422⟩
theorem seg258 : grid.Segment (ant band) initial at258 258 :=
  seg209.append (Frame.certify (n := 49) (by decide +kernel))

def at259 : Snapshot := ⟨(2,3),.east,0x22220000002984200000294a4200002637a4200004177a200002912a20000224422⟩
theorem seg259 : grid.Segment (ant band) initial at259 259 :=
  seg258.append (Frame.certify (n := 1) (by decide +kernel))

def at271 : Snapshot := ⟨(2,1),.west,0x22220000002aa4200000206a4200002847a4200005277a200002912a20000224422⟩
theorem seg271 : grid.Segment (ant band) initial at271 271 :=
  seg259.append (Frame.certify (n := 12) (by decide +kernel))

def at272 : Snapshot := ⟨(2,0),.south,0x22220000002aa4200000206a4200002857a4200005277a200002912a20000224422⟩
theorem seg272 : grid.Segment (ant band) initial at272 272 :=
  seg271.append (Frame.certify (n := 1) (by decide +kernel))

def at273 : Snapshot := ⟨(3,0),.east,0x22220000002aa4200000206a4200002857a4200005377a200002912a20000224422⟩
theorem seg273 : grid.Segment (ant band) initial at273 273 :=
  seg272.append (Frame.certify (n := 1) (by decide +kernel))

def at290 : Snapshot := ⟨(3,-1),.south,0x22220000002aa4200000426a4200004067a4200018477a200013912a20000224422⟩
theorem seg290 : grid.Segment (ant band) initial at290 290 :=
  seg273.append (Frame.certify (n := 17) (by decide +kernel))

def at291 : Snapshot := ⟨(4,-1),.east,0x22220000002aa4200000426a4200004067a4200018477a200014912a20000224422⟩
theorem seg291 : grid.Segment (ant band) initial at291 291 :=
  seg290.append (Frame.certify (n := 1) (by decide +kernel))

def at436 : Snapshot := ⟨(4,2),.south,0x22220000002aa4200000206a4200002857a4200005277a4200029477a4200249477a200024912a20000224422⟩
theorem seg436 : grid.Segment (ant band) initial at436 436 :=
  seg291.append (Frame.certify (n := 145) (by decide +kernel))

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

theorem evidence : Evidence band first last 82 2 true := by
  have ok : band.replay 82 first = some last := by decide +kernel
  refine ⟨?_,ok,by decide +kernel,
    Grouped.sound (key := (0, -5)) (by decide +kernel),by decide +kernel⟩
  intro s hit
  exact Zone.certify (Zone.leg ok) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hit

theorem cutoff : window.finished band = true := by decide +kernel
theorem match_panel : window.matchesPanel 4 band first at209 = true := by decide +kernel

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 209) :=
  Window.replay_entry seg209 cutoff match_panel

theorem classified : Classified band blank 209 82 2 true :=
  evidence.of_replay seg209 cutoff match_panel

theorem result : Flexible band blank 82 := classified.outcome

namespace At259

def band : Zone := {AtlasFrontier.Verified.LLLLLLRLRLR.band with frame := ⟨2,-1,4,7⟩, mask := 0xfffffff}
def first : Packed := ⟨(2,3),.east,0x202020002090800020904000206030000040100000209⟩
def last : Packed := ⟨(3,4),.east,0x20202020209080402090f0a02060e0700040c070002090400020409⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 259) :=
  Window.replay_entry (b := band) (a := first) seg259
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 259 82 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end At259

namespace Margin

def band : Zone := {AtlasFrontier.Verified.LLLLLLRLRLR.band with frame := ⟨2,-1,5,8⟩, mask := 0xffffffffff}
def first : Packed := ⟨(2,3),.east,0x2020200000209080000020904000002060300000004010000000209⟩
def last : Packed := ⟨(3,4),.east,0x202020200020908040002090f0a0002060e070000040c0700000209040000020409⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 259) :=
  Window.replay_entry (b := band) (a := first) seg259
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 259 82 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Margin

namespace At436

def band : Zone := {AtlasFrontier.Verified.LLLLLLRLRLR.band with frame := ⟨4,1,4,7⟩, mask := 0xfffffff}
def first : Packed := ⟨(4,2),.south,0x2020200020a0a00020006000208050000050200000209⟩
def last : Packed := ⟨(5,3),.south,0x2020202020a0a04020b110a0208050700050d070002090400020409⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 436) :=
  Window.replay_entry (b := band) (a := first) seg436
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 436 82 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end At436

end AtlasFrontier.Verified.LLLLLLRLRLR
