import Frontier320.Resume
import Frontier256.Checked
import TurmiteInterop.ReplayTile

/-! 432 dense prefixes of 256 moves, each reusable as a tile.
The suffixes to the proposed entrances remain open. Clocks sum separate walks. -/
namespace AtlasFrontier.Short.Through320
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem clocks :
    seeds.length = 135 ∧ seeds.length * 256 = 34560 ∧
    (rows.map Record.clock).sum = 269760778950 ∧
    (rows.map fun r => r.clock-256).sum = 269760744390 := by decide +kernel

theorem baseline :
    (Short.seeds ++ Through256.seeds ++ seeds).length = 432 ∧
    (Short.seeds ++ Through256.seeds ++ seeds).length * 256 = 110592 ∧
    ((Short.rows ++ Through256.rows ++ rows).map fun r => r.clock-256).sum = 799146217898 := by
  decide +kernel

open TurmiteInterop TurmiteInterop.SparseReplay

/-- All 432 saved states are tied to the same three literal rosters. -/
theorem correspondence :
    (Short.seeds ++ Through256.seeds ++ seeds).map Seed.row = Short.rows ++ Through256.rows ++ rows := by
  rw [List.map_append, Through256.correspondence, exact_rows]

/-- Reuse any of the 432 dense prefix proofs in a wider tiled frame.
No step beyond 256 is assumed here. -/
theorem tiled_prefix (r : Record) (mem : r ∈ Short.rows ++ Through256.rows ++ rows)
    (west east south north : Nat) :
    ∃ x ∈ Short.seeds ++ Through256.seeds ++ seeds, x.row = r ∧
      Segment (widen grid west east south north) (ant r.band) initial (liftTile west east south x.last) 256 := by
  rw [← correspondence] at mem
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨x,h,rfl,of_tile west east south north rfl rfl x.proof⟩

end AtlasFrontier.Short.Through320
