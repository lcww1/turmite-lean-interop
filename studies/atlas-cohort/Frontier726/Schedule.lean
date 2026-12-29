import Frontier726.Resume
import Frontier726.Reuse
import Frontier576.Verified
import Continue
import LocalStudy.Transfer

/-! Extend 55 openings to 4,096 moves and retain only the longest
verified control. The row and window equalities certify the replacement. -/
namespace AtlasFrontier.Short.Through726
open TurmiteInterop TurmiteInterop.SparseReplay
open Through320 (Prefix)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def localPrefix (x : Extended) : Prefix :=
  ⟨x.seed.row, wide, x.last, 4096, x.proof⟩

def longWalk : Prefix :=
  ⟨Moving.LLRRRRLRRLRLRLRR.saved.row, Continue.LLRRRRLRRLRLRLRR.grid,
    Continue.LLRRRRLRRLRLRLRR.at65536, 65536, Continue.LLRRRRLRRLRLRLRR.replay⟩

/-- An older word borrows the new proof all the way to the last common state. -/
def borrowed : Prefix :=
  ⟨Transfer.target,wide,Transfer.last,1327,Transfer.transferred⟩

def schedule : List Prefix :=
  (Through576.schedule.set (126+112) longWalk).set (126+151) borrowed ++ extended.map localPrefix

def plans := schedule.zip (Short.windows ++ Through256.windows ++ Through320.windows ++ Through420.windows ++ Through576.windows ++ windows)

theorem exact_schedule :
    schedule.map Prefix.row = Short.rows ++ Through256.rows ++ Through320.rows ++ Through420.rows ++ Through576.rows ++ rows := by rfl

theorem paired : plans.map Prod.fst = schedule := by rfl

theorem exact_plans :
    plans.map (fun p => (p.1.row,p.2)) =
      Short.reports ++ Through256.reports ++ Through320.reports ++ Through420.reports ++ Through576.reports ++ reports := by rfl

theorem horizons :
    schedule.length = 670 ∧
    schedule.countP (fun p => p.steps == 256) = 295 ∧
    schedule.countP (fun p => p.steps == 512) = 135 ∧
    schedule.countP (fun p => p.steps == 1024) = 106 ∧
    schedule.countP (fun p => p.steps == 1327) = 1 ∧
    schedule.countP (fun p => p.steps == 2048) = 77 ∧
    schedule.countP (fun p => p.steps == 4096) = 55 ∧
    schedule.countP (fun p => p.steps == 65536) = 1 ∧
    (schedule.map Prefix.steps).sum = 703023 ∧
    (schedule.map fun p => p.row.clock - p.steps).sum = 1306151177389 := by decide +kernel

theorem batch_horizons :
    extended.length = 55 ∧ extended.length * 4096 = 225280 ∧
    (rows.map Record.clock).sum = 137114358377 ∧
    (extended.map fun x => x.seed.row.clock - 4096).sum = 137114133097 := by decide +kernel

theorem scheduled_bounds :
    plans.all (fun p => decide (coversFrame p.2 p.1.frame ∧ p.1.steps ≤ p.1.row.clock)) = true :=
  by decide +kernel

/-- An exact suffix and entrance check discharge the original blank claim. -/
theorem resume_plan {p : Prefix} {w : Window} (mem : (p,w) ∈ plans)
    (rest : Remaining p.row w (decode p.frame p.last) (p.row.clock-p.steps)) :
    Classified p.row.band blank p.row.clock p.row.period p.row.minimum p.row.flex := by
  have report : (p.row,w) ∈ Short.reports ++ Through256.reports ++ Through320.reports ++ Through420.reports ++ Through576.reports ++ reports := by
    rw [← exact_plans]
    exact List.mem_map_of_mem mem
  have done : w.finished p.row.band = true := by
    simp only [List.mem_append] at report
    rcases report with ((((h|h)|h)|h)|h)|h
    · exact List.all_eq_true.mp Short.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through256.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through320.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through420.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through576.cutoffs.2 _ h
    · exact List.all_eq_true.mp cutoffs.2 _ h
  obtain ⟨sub,le⟩ := of_decide_eq_true (List.all_eq_true.mp scheduled_bounds _ mem)
  exact p.row.from_blank (resume_sparse p.proof sub le done rest)

end AtlasFrontier.Short.Through726
