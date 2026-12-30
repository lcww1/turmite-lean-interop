import Frontier12396.Windows
import Frontier12396.Extensions
import Frontier6668.Verified
import Mega24

/-! Replace one earlier prefix and add 6 schedules of 524,288 moves. -/
namespace AtlasFrontier.Short.Through12396
open TurmiteInterop TurmiteInterop.SparseReplay
open Through320 (Prefix)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem exact_rows : seeds.map Through726.Opening.row = rows := by rfl
theorem exact_seeds : extended.map Extended.seed = seeds := by rfl

theorem opening_counts :
    seeds.length = 6 ∧ seeds.countP Through726.Opening.borrowed = 2 := by decide +kernel

def localPrefix (x : Extended) : Prefix :=
  ⟨x.seed.row, wide, x.track.last, 524288, x.proof⟩

def longWalk : Prefix :=
  ⟨Moving.LLRRRRLRRLRLRLRR.saved.row, Mega24.LLRRRRLRRLRLRLRR.grid,
    Mega24.LLRRRRLRRLRLRLRR.at25165824, 25165824, Mega24.LLRRRRLRRLRLRLRR.replay⟩

def schedule : List Prefix :=
  Through6668.schedule.set (126+112) longWalk ++ extended.map localPrefix

def plans := schedule.zip (Short.windows ++ Through256.windows ++ Through320.windows ++ Through420.windows ++ Through576.windows ++ Through726.windows ++ Through876.windows ++ Through1124.windows ++ Through1296.windows ++ Through1662.windows ++ Through2060.windows ++ Through3048.windows ++ Through3884.windows ++ Through6668.windows ++ windows)

theorem exact_schedule :
    schedule.map Prefix.row = Short.rows ++ Through256.rows ++ Through320.rows ++ Through420.rows ++ Through576.rows ++ Through726.rows ++ Through876.rows ++ Through1124.rows ++ Through1296.rows ++ Through1662.rows ++ Through2060.rows ++ Through3048.rows ++ Through3884.rows ++ Through6668.rows ++ rows := by rfl

theorem paired : plans.map Prod.fst = schedule := by rfl

theorem exact_plans :
    plans.map (fun p => (p.1.row,p.2)) =
      Short.reports ++ Through256.reports ++ Through320.reports ++ Through420.reports ++ Through576.reports ++ Through726.reports ++ Through876.reports ++ Through1124.reports ++ Through1296.reports ++ Through1662.reports ++ Through2060.reports ++ Through3048.reports ++ Through3884.reports ++ Through6668.reports ++ reports := by rfl

theorem horizons :
    schedule.length = 862 ∧
    schedule.countP (fun p => p.steps == 256) = 295 ∧
    schedule.countP (fun p => p.steps == 512) = 135 ∧
    schedule.countP (fun p => p.steps == 1024) = 106 ∧
    schedule.countP (fun p => p.steps == 1327) = 1 ∧
    schedule.countP (fun p => p.steps == 2048) = 75 ∧
    schedule.countP (fun p => p.steps == 4096) = 53 ∧
    schedule.countP (fun p => p.steps == 8192) = 49 ∧
    schedule.countP (fun p => p.steps == 16384) = 35 ∧
    schedule.countP (fun p => p.steps == 32768) = 31 ∧
    schedule.countP (fun p => p.steps == 65536) = 24 ∧
    schedule.countP (fun p => p.steps == 131072) = 19 ∧
    schedule.countP (fun p => p.steps == 262144) = 14 ∧
    schedule.countP (fun p => p.steps == 524288) = 17 ∧
    schedule.countP (fun p => p.steps == 1048576) = 7 ∧
    schedule.countP (fun p => p.steps == 25165824) = 1 ∧
    (schedule.map Prefix.steps).sum = 51767855 ∧
    (schedule.map fun p => p.row.clock - p.steps).sum = 1669640457279 := by decide +kernel

theorem batch_horizons :
    extended.length = 6 ∧ extended.length * 524288 = 3145728 ∧
    (rows.map Record.clock).sum = 10296553309 ∧
    (extended.map fun x => x.seed.row.clock - 524288).sum = 10293407581 := by decide +kernel

theorem scheduled_bounds :
    plans.all (fun p => decide (coversFrame p.2 p.1.frame ∧ p.1.steps ≤ p.1.row.clock)) = true :=
  by decide +kernel

/-- An exact suffix and entrance check discharge the original blank claim. -/
theorem resume_plan {p : Prefix} {w : Window} (mem : (p,w) ∈ plans)
    (rest : Remaining p.row w (decode p.frame p.last) (p.row.clock-p.steps)) :
    Classified p.row.band blank p.row.clock p.row.period p.row.minimum p.row.flex := by
  have report : (p.row,w) ∈ Short.reports ++ Through256.reports ++ Through320.reports ++ Through420.reports ++ Through576.reports ++ Through726.reports ++ Through876.reports ++ Through1124.reports ++ Through1296.reports ++ Through1662.reports ++ Through2060.reports ++ Through3048.reports ++ Through3884.reports ++ Through6668.reports ++ reports := by
    rw [← exact_plans]
    exact List.mem_map_of_mem mem
  have done : w.finished p.row.band = true := by
    simp only [List.mem_append] at report
    rcases report with (((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h
    · exact List.all_eq_true.mp Short.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through256.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through320.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through420.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through576.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through726.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through876.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through1124.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through1296.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through1662.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through2060.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through3048.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through3884.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through6668.cutoffs.2 _ h
    · exact List.all_eq_true.mp cutoffs.2 _ h
  obtain ⟨sub,le⟩ := of_decide_eq_true (List.all_eq_true.mp scheduled_bounds _ mem)
  exact p.row.from_blank (resume_sparse p.proof sub le done rest)

end AtlasFrontier.Short.Through12396
