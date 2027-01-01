import PilotFiftySix.Options

/-! Where every optimal two-rectangle plan pays its extra cost. -/
namespace AtlasFrontier.PilotFiftySix
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem two_vs_three (d : Nat) :
    minimumCost d 2 = minimumCost d 3 + if d ≤ 4388 then 1881 else 1848 := by
  by_cases h : d ≤ 4388 <;> simp [minimumCost,low,h]

theorem location {d : Nat} (hd : Offset d) (i : Nat) :
    charge 2 (sample d i) = ask (sample d i) + if i < low d then 33 else 0 := by
  unfold charge ThreeLevels.raiseTo ask sample low
  unfold Offset at hd
  repeat' first | rfl | omega | split

theorem original :
    (endpoints 16384).filter (fun t => charge 2 t != ask t) = (endpoints 16384).take 56 ∧
    sample 16384 55 = 51249152 ∧ sample 16384 56 = 51265536 ∧
    minimumCost 16384 2 = 561099 ∧ minimumCost 16384 3 = 559251 ∧
    561099 - 559251 = 1848 := by decide +kernel

theorem offset_counts :
    ((List.range 16384).map (·+1)).countP (fun d => minimumCost d 2 - minimumCost d 3 == 1881)
      = 4388 ∧
    ((List.range 16384).map (·+1)).countP (fun d => minimumCost d 2 - minimumCost d 3 == 1848)
      = 11996 := by decide +kernel

end AtlasFrontier.PilotFiftySix
