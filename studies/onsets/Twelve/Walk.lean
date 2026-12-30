module

public import Eleven.Rectangle
public import TurmiteInterop.GroupedVisits
public import Cohort.Primitive

@[expose] public section


/-! Exact checkpoints for three entrance tests on one and the same walk.
See TWELVE.md for the source of the parameters and the time convention. -/

namespace AtlasFrontier.Verified.LLLLLRRLLRLL
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

def band : Zone := ⟨⟨1,-1,4,6⟩, 0xfffffe, ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.left],by decide⟩, (1,1)⟩
def first : Packed := ⟨(2,-1),.east,0x10101000109090004010500040b0500010700⟩
def last : Packed := ⟨(3,0),.east,0x101010101090902040d1109040b050601070f0601020800⟩
def window : Window := ⟨⟨-2,-2,10,10⟩,10⟩
abbrev grid := window.frame 4
abbrev track := TurmiteLean.Highways.orbit band.word

def at161 : Snapshot := ⟨(1,-2),.east,0x111100000019921000001a5921000016369100000491910000003411⟩
theorem seg161 : grid.Segment (ant band) initial at161 161 :=
  Frame.certify (by decide +kernel)

def at162 : Snapshot := ⟨(1,-1),.north,0x111100000019921000001a5921000016369100000491910000004411⟩
theorem seg162 : grid.Segment (ant band) initial at162 162 :=
  seg161.append (Frame.certify (n := 1) (by decide +kernel))

def at163 : Snapshot := ⟨(2,-1),.east,0x111100000019921000001a59210000163691000004a1910000004411⟩
theorem seg163 : grid.Segment (ant band) initial at163 163 :=
  seg162.append (Frame.certify (n := 1) (by decide +kernel))

def at186 : Snapshot := ⟨(1,-1),.south,0x1111000000199210000041592100004b5691000017b1910000114411⟩
theorem seg186 : grid.Segment (ant band) initial at186 186 :=
  seg163.append (Frame.certify (n := 23) (by decide +kernel))

def at187 : Snapshot := ⟨(2,-1),.east,0x1111000000199210000041592100004b569100001701910000114411⟩
theorem seg187 : grid.Segment (ant band) initial at187 187 :=
  seg186.append (Frame.certify (n := 1) (by decide +kernel))

def at222 : Snapshot := ⟨(1,3),.south,0x1111000000176110000017292100001526921000040669100001801910000114411⟩
theorem seg222 : grid.Segment (ant band) initial at222 222 :=
  seg187.append (Frame.certify (n := 35) (by decide +kernel))

def at223 : Snapshot := ⟨(2,3),.east,0x1111000000176210000017292100001526921000040669100001801910000114411⟩
theorem seg223 : grid.Segment (ant band) initial at223 223 :=
  seg222.append (Frame.certify (n := 1) (by decide +kernel))

def at235 : Snapshot := ⟨(2,1),.west,0x111100000019921000001a592100001626921000040669100001801910000114411⟩
theorem seg235 : grid.Segment (ant band) initial at235 235 :=
  seg223.append (Frame.certify (n := 12) (by decide +kernel))

def at236 : Snapshot := ⟨(2,0),.south,0x111100000019921000001a592100001636921000040669100001801910000114411⟩
theorem seg236 : grid.Segment (ant band) initial at236 236 :=
  seg235.append (Frame.certify (n := 1) (by decide +kernel))

def at237 : Snapshot := ⟨(3,0),.east,0x111100000019921000001a592100001636921000041669100001801910000114411⟩
theorem seg237 : grid.Segment (ant band) initial at237 237 :=
  seg236.append (Frame.certify (n := 1) (by decide +kernel))

def at254 : Snapshot := ⟨(3,-1),.south,0x1111000000199210000041592100004a46921000062669100001801910000114411⟩
theorem seg254 : grid.Segment (ant band) initial at254 254 :=
  seg237.append (Frame.certify (n := 17) (by decide +kernel))

def at260 : Snapshot := ⟨(2,0),.south,0x1111000000199210000041592100004b56921000172669100012801910000114411⟩
theorem seg260 : grid.Segment (ant band) initial at260 260 :=
  seg254.append (Frame.certify (n := 6) (by decide +kernel))

def at261 : Snapshot := ⟨(3,0),.east,0x1111000000199210000041592100004b56921000173669100012801910000114411⟩
theorem seg261 : grid.Segment (ant band) initial at261 261 :=
  seg260.append (Frame.certify (n := 1) (by decide +kernel))

def at384 : Snapshot := ⟨(4,2),.south,0x111100000019921000001a5921000016369210000406692100018366921001283669100012801910000114411⟩
theorem seg384 : grid.Segment (ant band) initial at384 384 :=
  seg261.append (Frame.certify (n := 123) (by decide +kernel))

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

theorem evidence : Evidence band first last 74 1 true := by
  have ok : band.replay 74 first = some last := by decide +kernel
  refine ⟨?_,ok,by decide +kernel,
    Grouped.sound (key := (0, 3)) (by decide +kernel),by decide +kernel⟩
  intro s hit
  exact Zone.certify (Zone.leg ok) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hit

theorem cutoff : window.finished band = true := by decide +kernel
theorem match_panel : window.matchesPanel 4 band first at187 = true := by decide +kernel

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 187) :=
  Window.replay_entry seg187 cutoff match_panel

theorem classified : Classified band blank 187 74 1 true :=
  evidence.of_replay seg187 cutoff match_panel

theorem result : Flexible band blank 74 := classified.outcome

namespace At223

def band : Zone := ⟨⟨2,-1,4,7⟩, 0xfffffff, ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.left],by decide⟩, (1,1)⟩
def first : Packed := ⟨(2,3),.east,0x101010001070600010702000105020000040000000108⟩
def last : Packed := ⟨(3,4),.east,0x10101010107060201070e0901050e0600040c060001080300010208⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 223) :=
  Window.replay_entry (b := band) (a := first) seg223
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 223 74 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end At223

namespace At384

def band : Zone := ⟨⟨4,1,4,7⟩, 0xfffffff, ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.left],by decide⟩, (1,1)⟩
def first : Packed := ⟨(4,2),.south,0x101010001090900010a05000106030000040000000108⟩
def last : Packed := ⟨(5,3),.south,0x101010101090902010a110901060f0600040c060001080300010208⟩

theorem entry : band.Entry first (TurmiteLean.Highways.orbit band.word 384) :=
  Window.replay_entry (b := band) (a := first) seg384
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 384 74 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end At384

end AtlasFrontier.Verified.LLLLLRRLLRLL
