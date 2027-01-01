import ScheduleTwentyFour
import PilotThirtyTwo

/-! Advance one scheduled prefix by eight stages. Preserve all other
rows, including the completed control at zero-based index 238. -/
namespace AtlasFrontier.Short.ScheduleThirtyTwo
open TurmiteInterop TurmiteInterop.SparseReplay
open Through320 (Prefix)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

open AtlasFrontier.PilotThirtyTwo in
def pilot : Prefix :=
  ⟨Bridge172.row,grid5,at33554432,33554432,replay⟩

def schedule := ScheduleTwentyFour.schedule.set 93 pilot
def plans := ScheduleTwentyFour.plans.set 93 (pilot,Bridge172.window)

theorem unchanged (i : Nat) (ne : i ≠ 93) :
    schedule[i]? = ScheduleTwentyFour.schedule[i]? :=
  List.getElem?_set_ne (Ne.symm ne)

theorem replacement :
    ScheduleTwentyFour.schedule[93]? = some ScheduleTwentyFour.pilot ∧
    schedule[93]? = some pilot ∧
    pilot.steps = ScheduleTwentyFour.pilot.steps + 8388608 ∧
    pilot.row.clock - pilot.steps = 66830336 + 8344 ∧
    66830336 = 4079 * 16384 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem retained : schedule[238]? = some Control100.longWalk :=
  (unchanged 238 (by decide)).trans ScheduleTwentyFour.retained

theorem exact_schedule :
    schedule.map Prefix.row = Through35252.schedule.map Prefix.row := by
  calc
    _ = ScheduleTwentyFour.schedule.map Prefix.row := by rfl
    _ = _ := ScheduleTwentyFour.exact_schedule

theorem paired : plans.map Prod.fst = schedule := by rfl

theorem exact_plans :
    plans.map (fun p => (p.1.row,p.2)) =
      Through35252.plans.map (fun p => (p.1.row,p.2)) := by
  calc
    _ = ScheduleTwentyFour.plans.map (fun p => (p.1.row,p.2)) := by rfl
    _ = _ := ScheduleTwentyFour.exact_plans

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
    schedule.countP (fun p => p.steps == 33554432) = 1 ∧
    schedule.countP (fun p => p.steps == 102375435) = 1 ∧
    schedule.countP (fun p => p.steps == p.row.clock) = 1 ∧
    (schedule.map Prefix.steps).sum = 164628794 ∧
    (schedule.map fun p => p.row.clock - p.steps).sum = 1675159575819 := by decide +kernel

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
  · exact ScheduleTwentyFour.resume_plan old rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  exact pilot.row.from_blank (resume_sparse pilot.proof fits le Bridge172.cutoff rest)

end AtlasFrontier.Short.ScheduleThirtyTwo
