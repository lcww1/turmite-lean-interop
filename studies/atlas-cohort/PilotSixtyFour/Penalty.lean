import PilotSixtyFour.Options

/-! All optimal three-frame schedules pay for the new northern strip
before first using it. The sample offset determines how often. -/
namespace AtlasFrontier.PilotSixtyFour
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000
set_option Elab.async false

def premium (d : Nat) := if d ≤ 3164 ∨ 12693 < d then 735 else 700

theorem three_vs_four (d : Nat) :
    minimumCost d 3 = minimumCost d 4 + premium d := by
  unfold minimumCost premium bucket
  repeat' first | omega | decide | split

theorem individual (t : Nat) :
    charge 3 t = ask t + if 62894485 < t ∧ t ≤ 63229020 then 35 else 0 := by
  rw [charge_three]
  unfold ThreeLevels.raiseTo ask
  repeat' first | rfl | omega | split

def pays (d i : Nat) :=
  (254 < i ∨ (i = 254 ∧ 12693 < d)) ∧ (i < 275 ∨ (i = 275 ∧ d ≤ 3164))

instance (d i : Nat) : Decidable (pays d i) := by unfold pays; infer_instance

theorem location {d : Nat} (hd : Offset d) (i : Nat) :
    charge 3 (sample d i) = ask (sample d i) + if pays d i then 35 else 0 := by
  rw [individual]
  unfold Offset at hd
  unfold sample pays
  split <;> split <;> omega

theorem original :
    (endpoints 16384).filter (fun t => charge 3 t != ask t) =
      ((endpoints 16384).drop 254).take 21 ∧
    sample 16384 254 = 62898176 ∧ sample 16384 274 = 63225856 ∧
    minimumCost 16384 3 = 608110 ∧ minimumCost 16384 4 = 607375 ∧
    608110 - 607375 = 735 := by decide +kernel

theorem offset_counts :
    ((List.range 16384).map (·+1)).countP (fun d => premium d == 735) = 6855 ∧
    ((List.range 16384).map (·+1)).countP (fun d => premium d == 700) = 9529 := by decide +kernel

end AtlasFrontier.PilotSixtyFour
