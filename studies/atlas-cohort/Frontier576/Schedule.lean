import Frontier576.Resume
import Frontier576.Extensions
import Frontier420.Audit
import Reuse

/-! Extend 77 dense prefixes to 2,048 moves and replace the previous
16,384-move control by the continuation from that exact checkpoint. -/
namespace AtlasFrontier.Short.Through576
open TurmiteInterop TurmiteInterop.SparseReplay
open Through320 (Prefix)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def mixed (x : Extended) : Prefix :=
  ⟨x.seed.row, wide, x.last, 2048, x.proof⟩

def longWalk : Prefix :=
  ⟨Moving.LLRRRRLRRLRLRLRR.saved.row, Reuse.LLRRRRLRRLRLRLRR.grid,
    Reuse.LLRRRRLRRLRLRLRR.at32768, 32768, Reuse.LLRRRRLRRLRLRLRR.replay⟩

theorem exact_seeds : extended.map Extended.seed = seeds := by rfl

def schedule : List Prefix :=
  Through420.schedule.set (126+112) longWalk ++ extended.map mixed

def plans := schedule.zip (Short.windows ++ Through256.windows ++ Through320.windows ++ Through420.windows ++ windows)

theorem exact_schedule :
    schedule.map Prefix.row = Short.rows ++ Through256.rows ++ Through320.rows ++ Through420.rows ++ rows := by rfl

theorem paired : plans.map Prod.fst = schedule := by rfl

theorem exact_plans :
    plans.map (fun p => (p.1.row,p.2)) =
      Short.reports ++ Through256.reports ++ Through320.reports ++ Through420.reports ++ reports := by rfl

theorem horizons :
    schedule.length = 615 ∧
    schedule.countP (fun p => p.steps == 256) = 296 ∧
    schedule.countP (fun p => p.steps == 512) = 135 ∧
    schedule.countP (fun p => p.steps == 1024) = 106 ∧
    schedule.countP (fun p => p.steps == 2048) = 77 ∧
    schedule.countP (fun p => p.steps == 32768) = 1 ∧
    (schedule.map Prefix.steps).sum = 443904 ∧
    (schedule.map fun p => p.row.clock - p.steps).sum = 1169037078131 := by decide +kernel

theorem batch_horizons :
    extended.length = 77 ∧ extended.length * 2048 = 157696 ∧
    (rows.map Record.clock).sum = 137842873482 ∧
    (extended.map fun x => x.seed.row.clock - 2048).sum = 137842715786 := by decide +kernel

theorem scheduled_bounds :
    plans.all (fun p => decide (coversFrame p.2 p.1.frame ∧ p.1.steps ≤ p.1.row.clock)) = true :=
  by decide +kernel

/-- An exact suffix and entrance check discharge the original blank claim. -/
theorem resume_plan {p : Prefix} {w : Window} (mem : (p,w) ∈ plans)
    (rest : Remaining p.row w (decode p.frame p.last) (p.row.clock-p.steps)) :
    Classified p.row.band blank p.row.clock p.row.period p.row.minimum p.row.flex := by
  have report : (p.row,w) ∈ Short.reports ++ Through256.reports ++ Through320.reports ++ Through420.reports ++ reports := by
    rw [← exact_plans]
    exact List.mem_map_of_mem mem
  have done : w.finished p.row.band = true := by
    simp only [List.mem_append] at report
    rcases report with (((h|h)|h)|h)|h
    · exact List.all_eq_true.mp Short.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through256.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through320.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through420.cutoffs.2 _ h
    · exact List.all_eq_true.mp cutoffs.2 _ h
  obtain ⟨sub,le⟩ := of_decide_eq_true (List.all_eq_true.mp scheduled_bounds _ mem)
  exact p.row.from_blank (resume_sparse p.proof sub le done rest)

end AtlasFrontier.Short.Through576
