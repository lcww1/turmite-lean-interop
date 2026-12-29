import Frontier876.Roster
import Frontier876.Extensions

/-! These counts come from the accepted interval instructions.
Only translated targets contribute to the number of reused moves. -/
namespace AtlasFrontier.Short.Through876
open Through726 (Opening)
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option autoImplicit false
set_option Elab.async false

theorem exact_rows : seeds.map Opening.row = rows := by rfl
theorem exact_seeds : extended.map Extended.seed = seeds := by rfl
theorem exact_tracks : extended.map Extended.track = tracks := by rfl

theorem reuse_counts :
    seeds.length = 45 ∧ seeds.countP Opening.borrowed = 9 ∧
    tracks.length = 45 ∧ tracks.countP (fun t => t.hits > 0) = 45 ∧
    (tracks.map Track.sources).sum = 980 ∧
    (tracks.map Track.hits).sum = 1568 ∧
    (tracks.map Track.reused).sum = 25088 ∧
    (tracks.map Track.active).sum = 652 ∧
    (tracks.map Track.reused).sum + seeds.countP Opening.borrowed * 256 = 27392 :=
  by decide +kernel

end AtlasFrontier.Short.Through876
