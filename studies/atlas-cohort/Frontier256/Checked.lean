import Frontier256.Resume
import ShortFrontier.Checked
import TurmiteInterop.ReplayTile

/-! 297 dense prefixes of 256 moves, each reusable as a tile.
The suffixes to the proposed entrances remain open. Clocks sum separate walks. -/
namespace AtlasFrontier.Short.Through256
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem clocks :
    seeds.length = 171 ∧ seeds.length * 256 = 43776 ∧
    (rows.map Record.clock).sum = 333812611104 ∧
    (rows.map fun r => r.clock-256).sum = 333812567328 := by decide +kernel

theorem both_batches :
    (Short.seeds ++ seeds).length = 297 ∧
    (Short.seeds ++ seeds).length * 256 = 76032 ∧
    ((Short.rows ++ rows).map fun r => r.clock-256).sum = 529385473508 := by
  decide +kernel

open TurmiteInterop TurmiteInterop.SparseReplay

/-- All 297 saved states are tied to the same two literal rosters. -/
theorem correspondence :
    (Short.seeds ++ seeds).map Seed.row = Short.rows ++ rows := by
  rw [List.map_append, Short.exact_rows, exact_rows]

/-- Reuse any of the 297 dense prefix proofs in a wider tiled frame.
No step beyond 256 is assumed here. -/
theorem tiled_prefix (r : Record) (mem : r ∈ Short.rows ++ rows)
    (l e s n : Nat) :
    ∃ x ∈ Short.seeds ++ seeds, x.row = r ∧
      Segment (widen grid l e s n) (ant r.band) initial (liftTile l e s x.last) 256 := by
  rw [← correspondence] at mem
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨x,h,rfl,of_tile l e s n rfl rfl x.proof⟩

end AtlasFrontier.Short.Through256
