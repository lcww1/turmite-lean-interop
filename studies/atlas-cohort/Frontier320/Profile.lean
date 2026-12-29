import Frontier320.Schedule
import TurmiteInterop.MovingProfile

/-! Tile changes for the 135 independent segments between clocks 256 and 512.
The count is a property of the literal walks, not a timer or a memory model. -/
namespace AtlasFrontier.Short.Through320
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.MovingReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def measured (x : Extended) :=
  (MovingReplay.loads wide (ant x.seed.row.band) 256 (liftTile 1 1 1 x.seed.last)).getD 0

def activeBlocks (r : Record) :=
  MovingReplay.blocks wide (ant r.band) 256 (walk (ant r.band) blank 256) none

theorem measured_eq (x : Extended) : measured x = activeBlocks x.seed.row := by
  have ok := of_decide_eq_true x.checked
  unfold measured activeBlocks
  rw [MovingReplay.loads_eq, ok, x.seed.proof.from_blank.1]
  have handover : SparseReplay.decode wide (liftTile 1 1 1 x.seed.last) = grid.decode x.seed.last :=
    decode_liftTile 1 1 1 1 rfl rfl x.seed.last
  rw [handover]
  rfl

/-- All 135 segments start cold. Within each segment a change
of tile starts a new run. The numbers are proposed in literal roster order. -/
def proposed : List Nat := [
  1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,17,
  1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
  1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,13,1,13,15,15,1,1,
  1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,5,1,1,1,1,14,1,
  1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

-- Separate reductions bound peak memory during elaboration and kernel replay.
private def group (i : Nat) := (extended.drop (15*i)).take 15
private def expected (i : Nat) := (proposed.drop (15*i)).take 15

private theorem g0 : (group 0).map measured = expected 0 := by decide +kernel
private theorem g1 : (group 1).map measured = expected 1 := by decide +kernel
private theorem g2 : (group 2).map measured = expected 2 := by decide +kernel
private theorem g3 : (group 3).map measured = expected 3 := by decide +kernel
private theorem g4 : (group 4).map measured = expected 4 := by decide +kernel
private theorem g5 : (group 5).map measured = expected 5 := by decide +kernel
private theorem g6 : (group 6).map measured = expected 6 := by decide +kernel
private theorem g7 : (group 7).map measured = expected 7 := by decide +kernel
private theorem g8 : (group 8).map measured = expected 8 := by decide +kernel

theorem computed : extended.map measured = proposed := by
  have parts : extended = group 0 ++ group 1 ++ group 2 ++ group 3 ++ group 4 ++
      group 5 ++ group 6 ++ group 7 ++ group 8 := by rfl
  rw [parts]
  simp only [List.map_append, g0, g1, g2, g3, g4, g5, g6, g7, g8]
  rfl

theorem profile : rows.map activeBlocks = proposed := by
  rw [← exact_rows, ← exact_seeds, ← computed, List.map_map, List.map_map]
  exact List.map_congr_left (fun x _ => (measured_eq x).symm)

theorem loads_total :
    (rows.map activeBlocks).sum = 220 ∧
    ((rows.map activeBlocks).map (fun k => k-1)).sum = 85 ∧
    (rows.map activeBlocks).countP (· == 1) = 128 ∧
    (rows.map activeBlocks).countP (1 < ·) = 7 := by
  rw [profile]
  decide +kernel

end AtlasFrontier.Short.Through320
