import Frontier576.Extensions
import Frontier576.Costs
import TurmiteInterop.CheckpointCost

/-! Verify prices on actual states, then check the small placement problem. -/
namespace AtlasFrontier.Short.Through576
open TurmiteInterop TurmiteInterop.CheckpointReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
set_option Elab.async false

def measure (x : Extended) := (prices x.start x.parts, layout x.parts)

theorem exact_prices : extended.map measure = proposed := by decide +kernel

theorem optimal_all :
    proposed.all (fun p => optimal p.1 p.2) = true := by decide +kernel

theorem lowest (x : Extended) (mem : x ∈ extended) :
    Legal (layout x.parts) ∧ ∀ ys, Legal ys → ys.length = (prices x.start x.parts).length →
      charge (prices x.start x.parts) (layout x.parts) ≤ charge (prices x.start x.parts) ys ∧
      (charge (prices x.start x.parts) (layout x.parts) = charge (prices x.start x.parts) ys →
        patches (layout x.parts) ≤ patches ys) := by
  have here : measure x ∈ proposed := exact_prices ▸ List.mem_map_of_mem mem
  exact optimal_sound (List.all_eq_true.mp optimal_all _ here)

def total (xs : List Bool) := (proposed.map fun p => charge p.1 xs).sum

theorem totals_checked :
    (options 7).length = 21 ∧ (proposed.map fun p => p.1.length).sum = 539 ∧
    (proposed.map fun p => charge p.1 p.2).sum = 1072 ∧
    (proposed.map fun p => patches p.2).sum = 55 ∧
    proposed.countP (fun p => patches p.2 == 0) = 41 ∧
    total [true,true,true,true,true,true,true] = 1174 ∧
    total [true,false,true,false,true,false,true] = 1079 ∧
    total [false,false,true,false,false,false,true] = 1041 ∧
    total [false,false,false,false,false,false,true] = 1028 ∧
    total [false,false,false,false,false,false,false] = 952 := by decide +kernel

theorem short_chains : extended.all (fun x => bounded 1 1 x.parts) = true :=
  by decide +kernel

end AtlasFrontier.Short.Through576
