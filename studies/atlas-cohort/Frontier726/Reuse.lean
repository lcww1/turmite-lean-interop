import Frontier726.Extensions

/-! Certified uses of pre-existing openings and translated 16-move blocks. -/
namespace AtlasFrontier.Short.Through726
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option autoImplicit false
set_option Elab.async false

theorem exact_seeds : extended.map Extended.seed = seeds := by rfl
theorem exact_tracks : extended.map Extended.track = tracks := by rfl

theorem reuse_counts :
    seeds.length = 55 ∧ seeds.countP Opening.borrowed = 15 ∧
    tracks.length = 55 ∧ tracks.countP (fun t => t.hits > 0) = 43 ∧
    (tracks.map Track.hits).sum = 271 ∧
    (tracks.map Track.footprint).sum = 2499 ∧
    (tracks.map Track.hits).sum * 16 + seeds.countP Opening.borrowed * 256 = 8176 :=
  by decide +kernel

end AtlasFrontier.Short.Through726
