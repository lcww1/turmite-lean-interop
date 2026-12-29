import Frontier420.Resume
import Frontier420.Six
import Frontier420.Profile
import Frontier320.Profile
import Patch.LLRRRRLRRLRLRLRR

/-! Track one verified blank endpoint per spelling. Keep the first 432
entries in roster order, replacing the previous long example in place. -/
namespace AtlasFrontier.Short.Through420
open TurmiteInterop TurmiteInterop.SparseReplay
open Through320 (Prefix)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def patched (x : Extended) : Prefix :=
  ⟨x.seed.row, wide, x.last, 1024, x.proof⟩

def longWalk : Prefix :=
  ⟨Moving.LLRRRRLRRLRLRLRR.saved.row, Patch.LLRRRRLRRLRLRLRR.grid,
    Patch.LLRRRRLRRLRLRLRR.at16384, 16384, Patch.LLRRRRLRRLRLRLRR.replay⟩

theorem exact_seeds : extended.map Extended.seed = seeds := by rfl

def schedule : List Prefix :=
  Through320.schedule.set (126+112) longWalk ++ extended.map patched

def plans := schedule.zip (Short.windows ++ Through256.windows ++ Through320.windows ++ windows)

theorem exact_schedule :
    schedule.map Prefix.row = Short.rows ++ Through256.rows ++ Through320.rows ++ rows := by rfl

theorem paired : plans.map Prod.fst = schedule := by rfl

theorem exact_plans :
    plans.map (fun p => (p.1.row,p.2)) =
      Short.reports ++ Through256.reports ++ Through320.reports ++ reports := by rfl

theorem horizons :
    schedule.length = 538 ∧
    schedule.countP (fun p => p.steps == 256) = 296 ∧
    schedule.countP (fun p => p.steps == 512) = 135 ∧
    schedule.countP (fun p => p.steps == 1024) = 106 ∧
    schedule.countP (fun p => p.steps == 16384) = 1 ∧
    (schedule.map Prefix.steps).sum = 269824 ∧
    (schedule.map fun p => p.row.clock - p.steps).sum = 1031194378729 := by decide +kernel

theorem batch_horizons :
    extended.length = 106 ∧ extended.length * 1024 = 108544 ∧
    (rows.map Record.clock).sum = 232048320063 ∧
    (extended.map fun x => x.seed.row.clock - 1024).sum = 232048211519 := by decide +kernel

theorem scheduled_bounds :
    plans.all (fun p => decide (coversFrame p.2 p.1.frame ∧ p.1.steps ≤ p.1.row.clock)) = true :=
  by decide +kernel

/-- An exact suffix and entrance check discharge the original blank claim. -/
theorem resume_plan {p : Prefix} {w : Window} (mem : (p,w) ∈ plans)
    (rest : Remaining p.row w (decode p.frame p.last) (p.row.clock-p.steps)) :
    Classified p.row.band blank p.row.clock p.row.period p.row.minimum p.row.flex := by
  have report : (p.row,w) ∈ Short.reports ++ Through256.reports ++ Through320.reports ++ reports := by
    rw [← exact_plans]
    exact List.mem_map_of_mem mem
  have done : w.finished p.row.band = true := by
    simp only [List.mem_append] at report
    rcases report with ((h|h)|h)|h
    · exact List.all_eq_true.mp Short.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through256.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through320.cutoffs.2 _ h
    · exact List.all_eq_true.mp cutoffs.2 _ h
  obtain ⟨sub,le⟩ := of_decide_eq_true (List.all_eq_true.mp scheduled_bounds _ mem)
  exact p.row.from_blank (resume_sparse p.proof sub le done rest)

end AtlasFrontier.Short.Through420
