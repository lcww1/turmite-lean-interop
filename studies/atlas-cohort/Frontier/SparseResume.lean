import Frontier.Resume
import TurmiteInterop.MovingReplay

namespace AtlasFrontier
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

/-- Use a checked tiled or moving prefix and require only the suffix
bound, pose and readings. The conclusion is the original entrance. -/
theorem resume_sparse {r : Record} {w : Window} {f : Replay.Frame} {snap : Snapshot} {k : Nat}
    (early : Segment f (ant r.band) initial snap k)
    (fits : coversFrame w f) (le : k ≤ r.clock) (done : w.finished r.band = true)
    (rest : Remaining r w (decode f snap) (r.clock-k)) : r.Hit :=
  resume_from early.from_blank.2 early.resume fits le done rest

end AtlasFrontier
