import PilotFortyEight.Options

/-! Exactly when does changing from six to five available rectangles cost
31 slots? The first two landings enclose a 7,170-move interval crossing a
block boundary. Only the sample offsets that hit this interval pay more. -/
namespace AtlasFrontier.PilotFortyEight
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def premium (d : Nat) := if d ≤ 4290 ∨ 13504 < d then 31 else 0

theorem five_vs_six (d : Nat) : minimumCost d 5 = minimumCost d 6 + premium d := by
  unfold premium minimumCost bucket
  repeat' first | omega | decide | split

theorem single_endpoint : (endpoints 16384).filter (fun t => charge 5 t != ask t) =
    [42696704] ∧ ask 42696704 = 930 ∧ charge 5 42696704 = 961 ∧
    minimumCost 16384 5 = 507967 ∧ minimumCost 16384 6 = 507936 := by decide +kernel

theorem individual (t : Nat) : charge 5 t =
    ask t + if 42693824 < t ∧ t ≤ 42700994 then 31 else 0 := by
  unfold charge ask
  repeat' first | rfl | omega | split

theorem location {d : Nat} (hd : Offset d) (i : Nat) :
    charge 5 (sample d i) = ask (sample d i) +
      if (i = 45 ∧ 13504 < d) ∨ (i = 46 ∧ d ≤ 4290) then 31 else 0 := by
  rw [individual]
  unfold Offset at hd
  unfold sample
  split <;> split <;> omega

theorem offset_counts :
    ((List.range 16384).map (·+1)).countP (fun d => premium d == 31) = 7170 ∧
    ((List.range 16384).map (·+1)).countP (fun d => premium d == 0) = 9214 ∧
    42700994 - 42693824 = 7170 := by decide +kernel

end AtlasFrontier.PilotFortyEight
