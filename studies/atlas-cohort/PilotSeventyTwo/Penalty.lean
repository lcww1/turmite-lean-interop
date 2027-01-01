import PilotSeventyTwo.Options

/-! All optimal three-frame schedules pay for the new northern strip
before first using it. The sample offset determines how often. -/
namespace AtlasFrontier.PilotSeventyTwo
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000
set_option Elab.async false

def premium (d : Nat) := if d ≤ 4339 ∨ 13976 < d then 2124 else 2160

theorem three_vs_four (d : Nat) :
    minimumCost d 3 = minimumCost d 4 + premium d := by
  unfold minimumCost premium bucket
  repeat' first | omega | decide | split

theorem individual (t : Nat) :
    charge 3 t = ask t + if 72700147 < t ∧ t ≤ 73676440 then 36 else 0 := by
  rw [charge_three]
  unfold ThreeLevels.raiseTo ask
  repeat' first | rfl | omega | split

def pays (d i : Nat) :=
  (341 < i ∨ (i = 341 ∧ 4339 < d)) ∧ (i < 400 ∨ (i = 400 ∧ d ≤ 13976))

instance (d i : Nat) : Decidable (pays d i) := by unfold pays; infer_instance

theorem location {d : Nat} (hd : Offset d) (i : Nat) :
    charge 3 (sample d i) = ask (sample d i) + if pays d i then 36 else 0 := by
  rw [individual]
  unfold Offset at hd
  unfold sample pays
  split <;> split <;> omega

theorem original :
    (endpoints 16384).filter (fun t => charge 3 t != ask t) =
      ((endpoints 16384).drop 341).take 59 ∧
    sample 16384 341 = 72712192 ∧ sample 16384 399 = 73662464 ∧
    minimumCost 16384 3 = 639845 ∧ minimumCost 16384 4 = 637721 ∧
    639845 - 637721 = 2124 := by decide +kernel

theorem offset_counts :
    ((List.range 16384).map (·+1)).countP (fun d => premium d == 2124) = 6747 ∧
    ((List.range 16384).map (·+1)).countP (fun d => premium d == 2160) = 9637 := by decide +kernel

end AtlasFrontier.PilotSeventyTwo
