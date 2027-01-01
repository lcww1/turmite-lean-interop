import PilotFiftySix.Offsets

/-! Apply the general frequency comparison to each sampling offset.
The shorter first phase is always the one that should be rounded up. -/
namespace AtlasFrontier.PilotFiftySix
open PilotSixteen (Margins)
open PilotTwentyFour (Sub slots)
open PilotForty (tight_sum)
open ThreeLevels (fee raiseTo)
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option Elab.async false

def budgets := [1,2,3]
def menu (k : Nat) := if k = 1 then [1122] else if k = 2 then [1089,1122] else levels
def charge (k t : Nat) :=
  if k = 1 then 1122 else if k = 2 then raiseTo 1056 1089 ask t else ask t
def minimumCost (d k : Nat) :=
  if k = 1 then 574464 else if k = 2 then exactCost d + 33 * low d else exactCost d

theorem peak (d : Nat) : ∃ t ∈ endpoints d, ask t = 1122 := by
  refine ⟨sample d 511,sample_mem _ (by decide),?_⟩
  unfold ask sample
  repeat' first | rfl | omega | split

theorem constant_cost (d : Nat) : cost d (fun _ => 1122) = 574464 := by
  unfold cost endpoints; rw [List.map_const',List.length_map,List.length_range,List.sum_replicate_nat]

theorem charge_cost {d : Nat} (hd : Offset d) {k : Nat} (hk : k ∈ budgets) :
    cost d (charge k) = minimumCost d k := by
  simp [budgets] at hk
  rcases hk with rfl | rfl | rfl
  · exact constant_cost d
  · have h := ThreeLevels.raising (endpoints d) ask (show 1056 ≤ 1089 by decide)
    change cost d (charge 2) = cost d ask + fee (endpoints d) ask 1056 1089 at h
    rw [(histogram hd).1,(histogram hd).2.1] at h
    exact h
  · exact (histogram hd).1

theorem numeric {k d : Nat} (hk : k ∈ budgets) (hd : Offset d)
    {p : Nat → Nat} {ns : List Nat}
    (valid : ∀ t ∈ endpoints d, p t ∈ ns ∧ ask t ≤ p t) (lim : ns.length ≤ k) :
    minimumCost d k ≤ cost d p ∧
    (cost d p = minimumCost d k → ∀ t ∈ endpoints d, p t = charge k t) := by
  have base : cost d (charge k) ≤ cost d p ∧
      (cost d p = cost d (charge k) → ∀ t ∈ endpoints d, p t = charge k t) := by
    simp [budgets] at hk
    rcases hk with rfl | rfl | rfl
    · obtain ⟨i,hi,eq⟩ := peak d
      obtain ⟨top,hi'⟩ := valid i hi
      have h (t : Nat) (ht : t ∈ endpoints d) : charge 1 t ≤ p t := by
        obtain ⟨used,_⟩ := valid t ht
        change 1122 ≤ p t
        match ns with
        | [] | [_] | _::_::_ => simp at lim top used <;> omega
      exact ⟨(tight_sum h).1,fun same t ht => ((tight_sum h).2 same.symm t ht).symm⟩
    · obtain ⟨le,eq⟩ := (ThreeLevels.optimal (show 1056 < 1089 by decide)
        (show 1089 < 1122 by decide) (fun t _ => (ask_spec t).2.2) (peak d)).2 p
          ⟨ns,lim,valid⟩
      have lt : fee (endpoints d) ask 1056 1089 < fee (endpoints d) ask 1089 1122 := by
        rw [(histogram hd).2.1,(histogram hd).2.2.1]
        exact strict d
      rw [Nat.min_eq_left (Nat.le_of_lt lt),
        ← ThreeLevels.raising _ _ (show 1056 ≤ 1089 by decide)] at le eq
      refine ⟨le,fun same => ?_⟩
      exact ((eq.mp same).resolve_right (fun h => (Nat.not_le_of_lt lt) h.1)).2
    · have h (t : Nat) (ht : t ∈ endpoints d) : charge 3 t ≤ p t := (valid t ht).2
      exact ⟨(tight_sum h).1,fun same t ht => ((tight_sum h).2 same.symm t ht).symm⟩
  rwa [charge_cost hd hk] at base

theorem menu_spec {k : Nat} (hk : k ∈ budgets) :
    (menu k).length = k ∧ ∀ t, charge k t ∈ menu k ∧
        slots grid0 (shape (charge k t)) = charge k t ∧ Sub (shape (ask t)) (shape (charge k t)) := by
  simp [budgets] at hk
  rcases hk with rfl | rfl | rfl
  all_goals refine ⟨rfl,?_⟩
  all_goals
    intro t
    have request := (ask_spec t).2.2
    simp [levels] at request
    unfold charge raiseTo
    rcases request with h | h | h <;> rw [h] <;> unfold PilotTwentyFour.Sub <;> decide

theorem optima : cuts.map (fun d => budgets.map (minimumCost d)) =
    [[574464,561066,559185],[574464,561066,559218],[574464,561099,559251]] := by decide +kernel

end AtlasFrontier.PilotFiftySix
