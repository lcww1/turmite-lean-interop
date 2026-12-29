import Frontier.Resume

namespace AtlasFrontier.Short
open TurmiteInterop TurmiteInterop.Replay
set_option autoImplicit false

/-- Every successful check proves the prefix actually fits in this small box. -/
def grid : Frame := ⟨-8,-8,16,16,4⟩

structure Seed where
  row : Record
  middle : Snapshot
  last : Snapshot
  checked : grid.chain (ant row.band) initial [(128,middle),(128,last)] = some (256,last)

theorem Seed.proof (x : Seed) : grid.Segment (ant x.row.band) initial x.last 256 :=
  Frame.chain_sound x.checked

end AtlasFrontier.Short
