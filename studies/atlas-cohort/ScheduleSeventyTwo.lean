import ScheduleSixtyFour
import PilotSeventyTwo

/-! Advance one scheduled prefix by eight stages. Preserve all other
rows, including the completed control at zero-based index 238. -/
namespace AtlasFrontier.Short.ScheduleSeventyTwo
open TurmiteInterop TurmiteInterop.SparseReplay
open Through320 (Prefix)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

open AtlasFrontier.PilotSeventyTwo in
def pilot : Prefix :=
  ⟨Bridge172.row,grid3,at75497472,75497472,replay⟩

def schedule := ScheduleSixtyFour.schedule.set 93 pilot
def plans := ScheduleSixtyFour.plans.set 93 (pilot,Bridge172.window)

theorem unchanged (i : Nat) (ne : i ≠ 93) :
    schedule[i]? = ScheduleSixtyFour.schedule[i]? :=
  List.getElem?_set_ne (Ne.symm ne)

theorem replacement :
    ScheduleSixtyFour.schedule[93]? = some ScheduleSixtyFour.pilot ∧
    schedule[93]? = some pilot ∧
    pilot.steps = ScheduleSixtyFour.pilot.steps + 8388608 ∧
    pilot.row.clock - pilot.steps = 24887296 + 8344 ∧
    24887296 = 1519 * 16384 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem retained : schedule[238]? = some Control100.longWalk :=
  (unchanged 238 (by decide)).trans ScheduleSixtyFour.retained

theorem exact_schedule :
    schedule.map Prefix.row = Through35252.schedule.map Prefix.row := by
  calc
    _ = ScheduleSixtyFour.schedule.map Prefix.row := by rfl
    _ = _ := ScheduleSixtyFour.exact_schedule

theorem paired : plans.map Prod.fst = schedule := by rfl

theorem exact_plans :
    plans.map (fun p => (p.1.row,p.2)) =
      Through35252.plans.map (fun p => (p.1.row,p.2)) := by
  calc
    _ = ScheduleSixtyFour.plans.map (fun p => (p.1.row,p.2)) := by rfl
    _ = _ := ScheduleSixtyFour.exact_plans

theorem horizons :
    schedule.length = 866 ∧
    schedule.countP (fun p => p.steps == 256) = 294 ∧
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
    schedule.countP (fun p => p.steps == 75497472) = 1 ∧
    schedule.countP (fun p => p.steps == 102375435) = 1 ∧
    schedule.countP (fun p => p.steps == p.row.clock) = 1 ∧
    (schedule.map Prefix.steps).sum = 206571834 ∧
    (schedule.map fun p => p.row.clock - p.steps).sum = 1675117632779 := by decide +kernel

theorem scheduled_bounds :
    plans.all (fun p => decide (coversFrame p.2 p.1.frame ∧ p.1.steps ≤ p.1.row.clock)) = true :=
  by decide +kernel

theorem pilot_plan : plans[93]? = some (pilot,Bridge172.window) := rfl

theorem resume_plan {p : Prefix} {w : Window} (mem : (p,w) ∈ plans)
    (rest : Remaining p.row w (decode p.frame p.last) (p.row.clock-p.steps)) :
    Classified p.row.band blank p.row.clock p.row.period p.row.minimum p.row.flex := by
  obtain ⟨fits,le⟩ := of_decide_eq_true (List.all_eq_true.mp scheduled_bounds _ mem)
  unfold plans at mem
  rcases List.mem_or_eq_of_mem_set mem with old | same
  · exact ScheduleSixtyFour.resume_plan old rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  exact pilot.row.from_blank (resume_sparse pilot.proof fits le Bridge172.cutoff rest)

end AtlasFrontier.Short.ScheduleSeventyTwo
