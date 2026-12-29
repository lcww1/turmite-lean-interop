import Frontier1124.Windows
import Frontier1124.Samples
import Frontier1124.Extensions
import Frontier876.Verified
import Quad

/-! Replace five earlier prefixes and add 35 schedules of 16,384 moves. -/
namespace AtlasFrontier.Short.Through1124
open TurmiteInterop TurmiteInterop.SparseReplay
open Through320 (Prefix)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem exact_rows : seeds.map Through726.Opening.row = rows := by rfl
theorem exact_seeds : extended.map Extended.seed = seeds := by rfl

theorem opening_counts :
    seeds.length = 35 ∧ seeds.countP Through726.Opening.borrowed = 5 := by decide +kernel

def localPrefix (x : Extended) : Prefix :=
  ⟨x.seed.row, wide, x.track.last, 16384, x.proof⟩

def longWalk : Prefix :=
  ⟨Moving.LLRRRRLRRLRLRLRR.saved.row, Quad.LLRRRRLRRLRLRLRR.grid,
    Quad.LLRRRRLRRLRLRLRR.at262144, 262144, Quad.LLRRRRLRRLRLRLRR.replay⟩

/-- Four of the six witness proofs strictly improve earlier endpoints.
Each literal rule is checked by the type of the segment proof. -/
def improved : List Prefix :=
  let before := Through876.schedule
  let p472 : Prefix := ⟨(before[548]'(by decide +kernel)).row, Sample4.grid, Sample4.at8192, 8192, Sample4.replay⟩
  let p524 : Prefix := ⟨(before[586]'(by decide +kernel)).row, Sample6.grid, Sample6.at8192, 8192, Sample6.replay⟩
  let p716 : Prefix := ⟨(before[616]'(by decide +kernel)).row, Sample2.grid, Sample2.at8192, 8192, Sample2.replay⟩
  let p588 : Prefix := ⟨(before[617]'(by decide +kernel)).row, Sample3.grid, Sample3.at8192, 8192, Sample3.replay⟩
  ((((before.set (126+112) longWalk).set 548 p472).set 586 p524).set 616 p716).set 617 p588

def schedule : List Prefix :=
  improved ++ extended.map localPrefix

def plans := schedule.zip (Short.windows ++ Through256.windows ++ Through320.windows ++ Through420.windows ++ Through576.windows ++ Through726.windows ++ Through876.windows ++ windows)

theorem exact_schedule :
    schedule.map Prefix.row = Short.rows ++ Through256.rows ++ Through320.rows ++ Through420.rows ++ Through576.rows ++ Through726.rows ++ Through876.rows ++ rows := by rfl

theorem paired : plans.map Prod.fst = schedule := by rfl

theorem exact_plans :
    plans.map (fun p => (p.1.row,p.2)) =
      Short.reports ++ Through256.reports ++ Through320.reports ++ Through420.reports ++ Through576.reports ++ Through726.reports ++ Through876.reports ++ reports := by rfl

theorem horizons :
    schedule.length = 750 ∧
    schedule.countP (fun p => p.steps == 256) = 295 ∧
    schedule.countP (fun p => p.steps == 512) = 135 ∧
    schedule.countP (fun p => p.steps == 1024) = 106 ∧
    schedule.countP (fun p => p.steps == 1327) = 1 ∧
    schedule.countP (fun p => p.steps == 2048) = 75 ∧
    schedule.countP (fun p => p.steps == 4096) = 53 ∧
    schedule.countP (fun p => p.steps == 8192) = 49 ∧
    schedule.countP (fun p => p.steps == 16384) = 35 ∧
    schedule.countP (fun p => p.steps == 262144) = 1 ∧
    (schedule.map Prefix.steps).sum = 1862191 ∧
    (schedule.map fun p => p.row.clock - p.steps).sum = 1432510419406 := by decide +kernel

theorem batch_horizons :
    extended.length = 35 ∧ extended.length * 16384 = 573440 ∧
    (rows.map Record.clock).sum = 58698745463 ∧
    (extended.map fun x => x.seed.row.clock - 16384).sum = 58698172023 := by decide +kernel

theorem scheduled_bounds :
    plans.all (fun p => decide (coversFrame p.2 p.1.frame ∧ p.1.steps ≤ p.1.row.clock)) = true :=
  by decide +kernel

/-- An exact suffix and entrance check discharge the original blank claim. -/
theorem resume_plan {p : Prefix} {w : Window} (mem : (p,w) ∈ plans)
    (rest : Remaining p.row w (decode p.frame p.last) (p.row.clock-p.steps)) :
    Classified p.row.band blank p.row.clock p.row.period p.row.minimum p.row.flex := by
  have report : (p.row,w) ∈ Short.reports ++ Through256.reports ++ Through320.reports ++ Through420.reports ++ Through576.reports ++ Through726.reports ++ Through876.reports ++ reports := by
    rw [← exact_plans]
    exact List.mem_map_of_mem mem
  have done : w.finished p.row.band = true := by
    simp only [List.mem_append] at report
    rcases report with ((((((h|h)|h)|h)|h)|h)|h)|h
    · exact List.all_eq_true.mp Short.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through256.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through320.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through420.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through576.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through726.cutoffs.2 _ h
    · exact List.all_eq_true.mp Through876.cutoffs.2 _ h
    · exact List.all_eq_true.mp cutoffs.2 _ h
  obtain ⟨sub,le⟩ := of_decide_eq_true (List.all_eq_true.mp scheduled_bounds _ mem)
  exact p.row.from_blank (resume_sparse p.proof sub le done rest)

end AtlasFrontier.Short.Through1124
