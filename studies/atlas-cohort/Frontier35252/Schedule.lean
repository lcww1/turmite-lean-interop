import Frontier35252.Windows
import Frontier35252.Extensions
import Frontier24504.Verified
import Mega40

/-! Replace one earlier prefix and add 2 schedules of 524,288 moves. -/
namespace AtlasFrontier.Short.Through35252
open TurmiteInterop TurmiteInterop.SparseReplay
open Through320 (Prefix)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem exact_rows : seeds.map Through726.Opening.row = rows := by rfl
theorem exact_seeds : extended.map Extended.seed = seeds := by rfl

theorem opening_counts :
    seeds.length = 2 ∧ seeds.countP Through726.Opening.borrowed = 0 := by decide +kernel

def localPrefix (x : Extended) : Prefix :=
  ⟨x.seed.row, wide, x.track.last, 524288, x.proof⟩

def longWalk : Prefix :=
  ⟨Moving.LLRRRRLRRLRLRLRR.saved.row, Mega40.LLRRRRLRRLRLRLRR.grid,
    Mega40.LLRRRRLRRLRLRLRR.at41943040, 41943040, Mega40.LLRRRRLRRLRLRLRR.replay⟩

def schedule : List Prefix :=
  Through24504.schedule.set (126+112) longWalk ++ extended.map localPrefix

def plans := schedule.zip (Short.windows ++ Through256.windows ++ Through320.windows ++ Through420.windows ++ Through576.windows ++ Through726.windows ++ Through876.windows ++ Through1124.windows ++ Through1296.windows ++ Through1662.windows ++ Through2060.windows ++ Through3048.windows ++ Through3884.windows ++ Through6668.windows ++ Through12396.windows ++ Through24504.windows ++ windows)

theorem exact_schedule :
    schedule.map Prefix.row = Short.rows ++ Through256.rows ++ Through320.rows ++ Through420.rows ++ Through576.rows ++ Through726.rows ++ Through876.rows ++ Through1124.rows ++ Through1296.rows ++ Through1662.rows ++ Through2060.rows ++ Through3048.rows ++ Through3884.rows ++ Through6668.rows ++ Through12396.rows ++ Through24504.rows ++ rows := by rfl

theorem paired : plans.map Prod.fst = schedule := by rfl

theorem exact_plans :
    plans.map (fun p => (p.1.row,p.2)) =
      Short.reports ++ Through256.reports ++ Through320.reports ++ Through420.reports ++ Through576.reports ++ Through726.reports ++ Through876.reports ++ Through1124.reports ++ Through1296.reports ++ Through1662.reports ++ Through2060.reports ++ Through3048.reports ++ Through3884.reports ++ Through6668.reports ++ Through12396.reports ++ Through24504.reports ++ reports := by rfl

theorem horizons :
    schedule.length = 866 ∧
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
    schedule.countP (fun p => p.steps == 524288) = 21 ∧
    schedule.countP (fun p => p.steps == 1048576) = 7 ∧
    schedule.countP (fun p => p.steps == 41943040) = 1 ∧
    (schedule.map Prefix.steps).sum = 70642223 ∧
    (schedule.map fun p => p.row.clock - p.steps).sum = 1675253562390 := by decide +kernel

theorem batch_horizons :
    extended.length = 2 ∧ extended.length * 524288 = 1048576 ∧
    (rows.map Record.clock).sum = 2503353290 ∧
    (extended.map fun x => x.seed.row.clock - 524288).sum = 2502304714 := by decide +kernel

theorem scheduled_bounds :
    plans.all (fun p => decide (coversFrame p.2 p.1.frame ∧ p.1.steps ≤ p.1.row.clock)) = true :=
  by decide +kernel

/-- An exact suffix and entrance check discharge the original blank claim. -/
theorem resume_plan {p : Prefix} {w : Window} (mem : (p,w) ∈ plans)
    (rest : Remaining p.row w (decode p.frame p.last) (p.row.clock-p.steps)) :
    Classified p.row.band blank p.row.clock p.row.period p.row.minimum p.row.flex := by
  have report : (p.row,w) ∈ Short.reports ++ Through256.reports ++ Through320.reports ++ Through420.reports ++ Through576.reports ++ Through726.reports ++ Through876.reports ++ Through1124.reports ++ Through1296.reports ++ Through1662.reports ++ Through2060.reports ++ Through3048.reports ++ Through3884.reports ++ Through6668.reports ++ Through12396.reports ++ Through24504.reports ++ reports := by
    rw [← exact_plans]
    exact List.mem_map_of_mem mem
  have done : w.finished p.row.band = true := by
    simp only [List.mem_append] at report
    rcases report with (((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h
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
    · exact List.all_eq_true.mp Through12396.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through24504.cutoffs.2 _ h
    · exact List.all_eq_true.mp cutoffs.2 _ h
  obtain ⟨sub,le⟩ := of_decide_eq_true (List.all_eq_true.mp scheduled_bounds _ mem)
  exact p.row.from_blank (resume_sparse p.proof sub le done rest)

end AtlasFrontier.Short.Through35252
