import Control80
import Mega88

/-! Preserve the entire prepared census and its window order. Replace
only the saved state for the long control, at zero-based index 238. -/
namespace AtlasFrontier.Short.Control88
open TurmiteInterop TurmiteInterop.SparseReplay
open Through320 (Prefix)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

/-- Retain the endpoint in the common terminal window. The tile-aligned
replay frame is too large to use as a bound on physical departures. -/
def longWalk : Prefix :=
  ⟨Moving.LLRRRRLRRLRLRLRR.saved.row, Mega56Handoff.grid,
    Mega88.widened, 92274688, Mega88.widened_prefix⟩

def schedule : List Prefix := Control80.schedule.set 238 longWalk
def plans := schedule.zip (Through35252.plans.map Prod.snd)

/-- At every other index the full saved prefix remains unchanged. -/
theorem unchanged (i : Nat) (ne : i ≠ 238) :
    schedule[i]? = Control80.schedule[i]? :=
  List.getElem?_set_ne (Ne.symm ne)

/-- The residual to the survey clock consists of the missing whole blocks
followed by the terminal segment checked in `Mega56Handoff`. -/
theorem bridge_length :
    schedule[238]? = some longWalk ∧ Control80.schedule[238]? = some Control80.longWalk ∧
    longWalk.steps = Control80.longWalk.steps + 8388608 ∧
    longWalk.row.clock - longWalk.steps = 10092544 + 8203 ∧
    10092544 = 616 * 16384 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem exact_schedule :
    schedule.map Prefix.row = Through35252.schedule.map Prefix.row := by rfl

theorem paired : plans.map Prod.fst = schedule := by rfl

theorem exact_plans :
    plans.map (fun p => (p.1.row,p.2)) =
      Through35252.plans.map (fun p => (p.1.row,p.2)) := by rfl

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
    schedule.countP (fun p => p.steps == 92274688) = 1 ∧
    (schedule.map Prefix.steps).sum = 120973871 ∧
    (schedule.map fun p => p.row.clock - p.steps).sum = 1675203230742 := by decide +kernel

theorem scheduled_bounds :
    plans.all (fun p => decide (coversFrame p.2 p.1.frame ∧ p.1.steps ≤ p.1.row.clock)) = true :=
  by decide +kernel

/-- An exact suffix and entrance check discharge the original blank claim. -/
theorem resume_plan {p : Prefix} {w : Window} (mem : (p,w) ∈ plans)
    (rest : Remaining p.row w (decode p.frame p.last) (p.row.clock-p.steps)) :
    Classified p.row.band blank p.row.clock p.row.period p.row.minimum p.row.flex := by
  have report : (p.row,w) ∈ Short.reports ++ Through256.reports ++ Through320.reports ++ Through420.reports ++ Through576.reports ++ Through726.reports ++ Through876.reports ++ Through1124.reports ++ Through1296.reports ++ Through1662.reports ++ Through2060.reports ++ Through3048.reports ++ Through3884.reports ++ Through6668.reports ++ Through12396.reports ++ Through24504.reports ++ Through35252.reports := by
    rw [← Through35252.exact_plans,← exact_plans]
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
    · exact List.all_eq_true.mp Through35252.cutoffs.2 _ h
  obtain ⟨sub,le⟩ := of_decide_eq_true (List.all_eq_true.mp scheduled_bounds _ mem)
  exact p.row.from_blank (resume_sparse p.proof sub le done rest)

theorem compact_resume {w : Window} (mem : (longWalk,w) ∈ plans)
    (rest : Remaining longWalk.row w
      (SparseReplay.decode Mega88.LLRRRRLRRLRLRLRR.tight Mega88.LLRRRRLRRLRLRLRR.reduced)
      (longWalk.row.clock-92274688)) :
    Classified longWalk.row.band blank longWalk.row.clock
      longWalk.row.period longWalk.row.minimum longWalk.row.flex := by
  apply resume_plan mem
  rw [← Mega88.tight_endpoint, Mega88.widened_endpoint] at rest
  exact rest

theorem scheduled_control : ∃ w, (longWalk,w) ∈ plans := by
  have inside : 238 < plans.length := by
    have h := congrArg List.length paired
    rw [List.length_map, horizons.1] at h
    omega
  exact ⟨plans[238].2, List.getElem_mem inside⟩

end AtlasFrontier.Short.Control88
