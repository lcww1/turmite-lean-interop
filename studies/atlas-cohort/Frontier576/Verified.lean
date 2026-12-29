import Frontier576.Audit
import Frontier576.Payload
import Frontier576.Planner

/-! Import the cumulative proof, direct payload accounting and planner
together so a fresh checker needs to replay shared dependencies only once. -/

namespace AtlasFrontier.Short.Through576.Horizontal
open TurmiteInterop TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier.LLLLRLRRLLLLRLLL
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- One line attaining the coarse minimum contains four distinct residue classes. -/
theorem four_counts :
    let keys := (departures band period a0).reverse.map (driftKey band.drift)
    ([0,1,2,3] : List Int).map (fun x => keys.count (x,-382)) = [3,3,2,2] ∧
    (lineBlock sample.row).count (lineKey band.drift (0,-382)) = 10 :=
  by decide +kernel

end AtlasFrontier.Short.Through576.Horizontal

namespace AtlasFrontier.Short.Through576.Longer
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.CheckpointReplay
open AtlasFrontier.Reuse.LLRRRRLRRLRLRLRR (at16384)
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)

theorem start_pruned : at16384.board.Pruned := by
  simp [at16384,Patch.LLRRRRLRRLRLRLRR.at16384,Board.Pruned]

/-- Compare the mixed certificate with any other accepted legal encoding
of the same suffix. The independent chain check uses the same input data. -/
theorem least_payload {ds : List Checkpoint}
    (other : CheckpointReplay.chain Reuse.LLRRRRLRRLRLRLRR.grid (ant band) at16384 256 ds = true)
    (legal : Legal (layout ds)) (len : ds.length = 64) :
    405 ≤ supplied ds ∧ (405 = supplied ds → 30 ≤ patches (layout ds)) := by
  have h := (plan_best costs).least (layout ds) legal
    (by simp [layout,len,scores.1]) (by simp)
  have size : alternative.length = 64 := by
    have eq := congrArg List.length encoded.1
    rw [(plan_best costs).length,scores.1] at eq
    simpa [layout] using eq
  have same := (same_prices checked other (len.trans size.symm)).1.trans encoded.2.2.1
  rw [supplied_eq start_pruned other,same]
  unfold Choice.beats at h
  rwa [scores.2.2.1,scores.2.2.2] at h

end AtlasFrontier.Short.Through576.Longer
