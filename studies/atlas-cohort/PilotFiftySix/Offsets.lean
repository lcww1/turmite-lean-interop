import PilotFiftySix.Plans
import PilotFiftySix.ThreeLevels

/-! Each of the two landings changes a single sampled requirement as
the offset varies. The schedule therefore has just three possible rows. -/
namespace AtlasFrontier.PilotFiftySix
open ThreeLevels (fee total)
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

def cuts := [4388,8283,16384]
def bucket (d : Nat) := if d ≤ 4388 then 4388 else if d ≤ 8283 then 8283 else 16384

theorem bucket_mem (d : Nat) : bucket d ∈ cuts := by
  unfold bucket
  repeat' first | decide | split

theorem demand_eq {d : Nat} (hd : Offset d) (i : Nat) :
    ask (sample d i) = ask (sample (bucket d) i) := by
  unfold Offset at hd
  have eq (t : Nat) (ht : t = 51253540 ∨ t = 56975451) :
      sample d i ≤ t ↔ sample (bucket d) i ≤ t := by
    unfold sample bucket
    repeat' first | omega | split
  unfold ask
  simp only [eq 51253540 (Or.inl rfl),eq 56975451 (Or.inr rfl)]

theorem requests {d : Nat} (hd : Offset d) :
    (endpoints d).map ask = (endpoints (bucket d)).map ask := by
  unfold endpoints
  rw [List.map_map,List.map_map]
  exact List.map_congr_left fun i _ => demand_eq hd i

def low (d : Nat) := if d ≤ 4388 then 57 else 56
def middle (d : Nat) := if 4388 < d ∧ d ≤ 8283 then 350 else 349
def high (d : Nat) := if d ≤ 8283 then 106 else 107

def exactCost (d : Nat) := 1056 * low d + 1089 * middle d + 1122 * high d

theorem finite_table : cuts.all (fun s => decide (
    cost s ask = exactCost s ∧
    fee (endpoints s) ask 1056 1089 = 33 * low s ∧
    fee (endpoints s) ask 1089 1122 = 33 * middle s ∧
    (endpoints s).countP (fun t => ask t == 1122) = high s)) := by decide +kernel

theorem histogram {d : Nat} (hd : Offset d) :
    cost d ask = exactCost d ∧
    fee (endpoints d) ask 1056 1089 = 33 * low d ∧
    fee (endpoints d) ask 1089 1122 = 33 * middle d ∧
    (endpoints d).countP (fun t => ask t == 1122) = high d := by
  have h := of_decide_eq_true (List.all_eq_true.mp finite_table _ (bucket_mem d))
  have count (x : Nat) :
      (endpoints d).countP (fun t => ask t == x) =
      (endpoints (bucket d)).countP (fun t => ask t == x) := by
    have eq := congrArg (List.countP (fun y => y == x)) (requests hd)
    simpa only [List.countP_map,Function.comp_def] using eq
  have same : low (bucket d) = low d ∧ middle (bucket d) = middle d ∧ high (bucket d) = high d := by
    unfold low middle high bucket
    repeat' first | omega | split
  unfold cost exactCost fee at h ⊢
  rw [requests hd,count 1056,count 1089,count 1122]
  rwa [same.1,same.2.1,same.2.2] at h

theorem strict (d : Nat) : 33 * low d < 33 * middle d := by
  unfold low middle
  split <;> split <;> omega

end AtlasFrontier.PilotFiftySix
