module

public import Eleven.Rectangle
public import TurmiteInterop.GroupedVisits
public import Cohort.Primitive

@[expose] public section


/-! Exact checkpoints for three entrance tests on one and the same walk.
See THIRTEEN.md for the source of the parameters and the time convention. -/

namespace AtlasFrontier.Verified.LLLLLLRRRRLRL
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

def band : Zone := ⟨⟨1,-2,5,8⟩, 0xf7ffeffdc4, ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.right,.left],by decide⟩, (2,2)⟩
def first : Packed := ⟨(3,-2),.east,0x202020000020b0b0000050206000005000600000109010000010205⟩
def last : Packed := ⟨(5,0),.east,0x202020200020b0b0402050f130b04050d13140b010911070701040a04070002040a010000020205⟩
def window : Window := ⟨⟨-2,-2,11,11⟩,6⟩
abbrev grid := window.frame 4
abbrev track := TurmiteLean.Highways.orbit band.word

def at209 : Snapshot := ⟨(1,-2),.east,0x222200000002bb42000000306b42000003947b20000005b2b200000004522⟩
theorem seg209 : grid.Segment (ant band) initial at209 209 :=
  Frame.certify (by decide +kernel)

def at210 : Snapshot := ⟨(1,-1),.north,0x222200000002bb42000000306b42000003947b20000005b2b200000005522⟩
theorem seg210 : grid.Segment (ant band) initial at210 210 :=
  seg209.append (Frame.certify (n := 1) (by decide +kernel))

def at211 : Snapshot := ⟨(2,-1),.east,0x222200000002bb42000000306b42000003947b20000005c2b200000005522⟩
theorem seg211 : grid.Segment (ant band) initial at211 211 :=
  seg210.append (Frame.certify (n := 1) (by decide +kernel))

def at232 : Snapshot := ⟨(2,-2),.south,0x222200000002bb42000000526b42000005067b2000001912b200000115522⟩
theorem seg232 : grid.Segment (ant band) initial at232 232 :=
  seg211.append (Frame.certify (n := 21) (by decide +kernel))

def at233 : Snapshot := ⟨(3,-2),.east,0x222200000002bb42000000526b42000005067b2000001912b200000125522⟩
theorem seg233 : grid.Segment (ant band) initial at233 233 :=
  seg232.append (Frame.certify (n := 1) (by decide +kernel))

def at290 : Snapshot := ⟨(1,3),.south,0x222200000002a9320000002a4b42000002847b42000006277b2000002a12b200000225522⟩
theorem seg290 : grid.Segment (ant band) initial at290 290 :=
  seg233.append (Frame.certify (n := 57) (by decide +kernel))

def at291 : Snapshot := ⟨(2,3),.east,0x222200000002a9420000002a4b42000002847b42000006277b2000002a12b200000225522⟩
theorem seg291 : grid.Segment (ant band) initial at291 291 :=
  seg290.append (Frame.certify (n := 1) (by decide +kernel))

def at302 : Snapshot := ⟨(3,-1),.south,0x222200000002bb420000002c6b42000002957b42000007377b2000002a12b200000225522⟩
theorem seg302 : grid.Segment (ant band) initial at302 302 :=
  seg291.append (Frame.certify (n := 11) (by decide +kernel))

def at323 : Snapshot := ⟨(2,1),.west,0x222200000002bb42000000416b42000004067b4200002a477b2000024a12b200000225522⟩
theorem seg323 : grid.Segment (ant band) initial at323 323 :=
  seg302.append (Frame.certify (n := 21) (by decide +kernel))

def at389 : Snapshot := ⟨(3,2),.west,0x222200000002bb42000000306b42000003937b42000005177b4200002a477b2000024a12b200000225522⟩
theorem seg389 : grid.Segment (ant band) initial at389 389 :=
  seg323.append (Frame.certify (n := 66) (by decide +kernel))

def at390 : Snapshot := ⟨(3,1),.south,0x222200000002bb42000000306b42000003947b42000005177b4200002a477b2000024a12b200000225522⟩
theorem seg390 : grid.Segment (ant band) initial at390 390 :=
  seg389.append (Frame.certify (n := 1) (by decide +kernel))

def at391 : Snapshot := ⟨(4,1),.east,0x222200000002bb42000000306b42000003947b42000005277b4200002a477b2000024a12b200000225522⟩
theorem seg391 : grid.Segment (ant band) initial at391 391 :=
  seg390.append (Frame.certify (n := 1) (by decide +kernel))

def at412 : Snapshot := ⟨(4,0),.south,0x222200000002bb42000000526b42000005067b42000019477b4200013a477b2000024a12b200000225522⟩
theorem seg412 : grid.Segment (ant band) initial at412 412 :=
  seg391.append (Frame.certify (n := 21) (by decide +kernel))

def at413 : Snapshot := ⟨(5,0),.east,0x222200000002bb42000000526b42000005067b42000019477b4200014a477b2000024a12b200000225522⟩
theorem seg413 : grid.Segment (ant band) initial at413 413 :=
  seg412.append (Frame.certify (n := 1) (by decide +kernel))

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

theorem evidence : Evidence band first last 180 2 true := by
  have ok : band.replay 180 first = some last := by decide +kernel
  refine ⟨?_,ok,by decide +kernel,
    Grouped.sound (key := (0, -5)) (by decide +kernel),by decide +kernel⟩
  intro s hit
  exact Zone.certify (Zone.leg ok) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hit

theorem cutoff : window.finished band = true := by decide +kernel
theorem match_panel : window.matchesPanel 4 band first at233 = true := by decide +kernel

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 233) :=
  Window.replay_entry seg233 cutoff match_panel

theorem classified : Classified band blank 233 180 2 true :=
  evidence.of_replay seg233 cutoff match_panel

theorem result : Flexible band blank 180 := classified.outcome

namespace At291

def band : Zone := {AtlasFrontier.Verified.LLLLLLRRRRLRL.band with frame := ⟨2,-1,5,8⟩, mask := 0xffffffffff}
def first : Packed := ⟨(2,3),.east,0x202020000020a090000020a0400000208040000000602000000020a⟩
def last : Packed := ⟨(4,5),.east,0x202020200020a090402020a110b04020811140b00060f140700020a11070002040a04000002040a⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 291) :=
  Window.replay_entry (b := band) (a := first) seg291
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 291 180 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end At291

namespace Margin

def band : Zone := {AtlasFrontier.Verified.LLLLLLRRRRLRL.band with frame := ⟨2,-1,7,10⟩, mask := 0x3fffffffffffffffff}
def first : Packed := ⟨(2,3),.east,0x2020200000000020a0900000000020a0400000000020804000000000006020000000000020a⟩
def last : Packed := ⟨(4,5),.east,0x2020202000000020a0904020000020a110b040000020811140b000000060f1407000000020a110700000002040a040000000002040a⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 291) :=
  Window.replay_entry (b := band) (a := first) seg291
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 291 180 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Margin

end AtlasFrontier.Verified.LLLLLLRRRRLRL
