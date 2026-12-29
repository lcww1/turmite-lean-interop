import Frontier320.Checked
import Frontier320.Extensions
import Frontier.SparseResume
import Moving.LLRRRRLRRLRLRLRR

/-! One proved endpoint per spelling. A longer prefix replaces its own
earlier checkpoint in the totals. No physical move is counted twice. -/
namespace AtlasFrontier.Short.Through320
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

structure Prefix where
  row : Record
  frame : Replay.Frame
  last : Snapshot
  steps : Nat
  proof : Segment frame (ant row.band) initial last steps

namespace Prefix

def dense (s : Seed) : Prefix :=
  ⟨s.row, widen grid 0 0 0 0, liftTile 0 0 0 s.last, 256,
    of_tile 0 0 0 0 rfl rfl s.proof⟩

def extendedTile (x : Extended) : Prefix := ⟨x.seed.row, wide, x.last, 512, x.proof⟩

open AtlasFrontier.Moving.LLRRRRLRRLRLRLRR in
def longWalk : Prefix :=
  ⟨saved.row, Moving.LLRRRRLRRLRLRLRR.grid, at4096, 4096, replay⟩

end Prefix

theorem exact_seeds : extended.map Extended.seed = seeds := by rfl

/-- Entry 112 (zero-based) in the 171-row list is the 4,096-move example.
The explicit roster equality below checks the replacement. -/
def schedule : List Prefix :=
  Short.seeds.map Prefix.dense ++
  (Through256.seeds.map Prefix.dense).set 112 Prefix.longWalk ++
  extended.map Prefix.extendedTile

def plans := schedule.zip (Short.windows ++ Through256.windows ++ windows)

theorem exact_schedule :
    schedule.map Prefix.row = Short.rows ++ Through256.rows ++ rows := by rfl

theorem paired : plans.map Prod.fst = schedule := by rfl

theorem exact_plans :
    plans.map (fun p => (p.1.row,p.2)) = Short.reports ++ Through256.reports ++ reports := by rfl

theorem horizons :
    schedule.length = 432 ∧
    schedule.countP (fun p => p.steps == 256) = 296 ∧
    schedule.countP (fun p => p.steps == 512) = 135 ∧
    schedule.countP (fun p => p.steps == 4096) = 1 ∧
    (schedule.map Prefix.steps).sum = 148992 ∧
    (schedule.map fun p => p.row.clock - p.steps).sum = 799146179498 := by decide +kernel

theorem batch_horizons :
    extended.length = 135 ∧ extended.length * 512 = 69120 ∧
    (extended.map fun x => x.seed.row.clock - 512).sum = 269760709830 := by decide +kernel

theorem scheduled_bounds :
    plans.all (fun p => decide (coversFrame p.2 p.1.frame ∧ p.1.steps ≤ p.1.row.clock)) = true :=
  by decide +kernel

/-- The checked part starts from blank. Only the remaining moves and the
endpoint tests are premises, even if a previous prefix has been replaced. -/
theorem resume_plan {p : Prefix} {w : Window} (mem : (p,w) ∈ plans)
    (rest : Remaining p.row w (decode p.frame p.last) (p.row.clock-p.steps)) :
    Classified p.row.band blank p.row.clock p.row.period p.row.minimum p.row.flex := by
  have report : (p.row,w) ∈ Short.reports ++ Through256.reports ++ reports := by
    rw [← exact_plans]
    exact List.mem_map_of_mem mem
  have done : w.finished p.row.band = true := by
    simp only [List.mem_append] at report
    rcases report with (h|h)|h
    · exact List.all_eq_true.mp Short.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through256.cutoffs.2 _ h
    · exact List.all_eq_true.mp cutoffs.2 _ h
  obtain ⟨sub,le⟩ := of_decide_eq_true (List.all_eq_true.mp scheduled_bounds _ mem)
  exact p.row.from_blank (resume_sparse p.proof sub le done rest)

end AtlasFrontier.Short.Through320
