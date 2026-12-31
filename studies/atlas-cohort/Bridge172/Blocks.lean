import Bridge172.Data
import Bridge172.Endpoint
import ShortFrontier.Batch16

/-! Verify nine local blocks, allowing a cut anywhere in the last one.
The prefix from blank to the first proposed state remains open. -/
namespace AtlasFrontier.Bridge172
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band clock)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

abbrev row := record clock AtlasFrontier.LLRRRLLLLLLRRLRL.evidence
/-- Same finite bound as Short.windows[93], without loading the other Atlas rows. -/
def window : Window := ⟨⟨-316,-313,623,627⟩,32⟩
abbrev grid := window.frame 4

theorem part100385792 : Segment grid (ant band) at100384768 at100385792 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part100386816 : Segment grid (ant band) at100385792 at100386816 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part100387840 : Segment grid (ant band) at100386816 at100387840 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part100388864 : Segment grid (ant band) at100387840 at100388864 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part100389888 : Segment grid (ant band) at100388864 at100389888 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part100390912 : Segment grid (ant band) at100389888 at100390912 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part100391936 : Segment grid (ant band) at100390912 at100391936 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part100392960 : Segment grid (ant band) at100391936 at100392960 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem part100393984 : Segment grid (ant band) at100392960 at100393984 1024 :=
  MovingReplay.certify (by decide +kernel)

theorem firstEight : Segment grid (ant band) at100384768 at100392960 8192 :=
  Segment.append
    ((part100385792.append part100386816).append (part100387840.append part100388864))
    ((part100389888.append part100390912).append (part100391936.append part100392960))

abbrev cut (n : Nat) (h : n ≤ 1024) :=
  ReplayCut.checkpoint part100393984 (by decide) h

theorem suffix (i : Nat) (hi : i ≤ 1024) :
    Segment grid (ant band) at100384768 (cut i hi) (8192+i) :=
  firstEight.append (ReplayCut.cut part100393984 (by decide) hi).2.1

end AtlasFrontier.Bridge172
