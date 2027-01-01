import PilotForty.Plans

/-! Certify the unique optimal price sequence at each budget.
The finite search compares at most 64 subsets for each budget.
Both its lower bound and equality case transfer to arbitrary capacities. -/
namespace AtlasFrontier.PilotForty
open PilotSixteen (Margins)
open PilotTwentyFour (Sub slots)
open PilotThirtyTwo (choices)
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

def budgets := [1,2,3,4,5,6]

def minimumCost (k : Nat) :=
  if k = 1 then 460288 else if k = 2 then 446252 else if k = 3 then 437262
  else if k = 4 then 434913 else if k = 5 then 433086 else 432978

def menu (k : Nat) :=
  if k = 1 then [899] else if k = 2 then [870,899] else if k = 3 then [812,870,899]
  else if k = 4 then [783,812,870,899] else if k = 5 then [783,812,841,870,899] else levels

theorem search : budgets.all (fun k => (choices levels).all (fun os => decide
    (899 ∈ os → os.length ≤ k →
      minimumCost k ≤ weighted (price 899 os) ∧
      (minimumCost k = weighted (price 899 os) → os = menu k)))) := by decide +kernel

def charge (k t : Nat) := price 899 (menu k) (ask t)

theorem numeric {k : Nat} (hk : k ∈ budgets) {p : Nat → Nat} {ns : List Nat}
    (valid : ∀ t ∈ endpoints, p t ∈ ns ∧ ask t ≤ p t) (lim : ns.length ≤ k) :
    minimumCost k ≤ cost p ∧
    (cost p = minimumCost k → ∀ t ∈ endpoints, p t = charge k t) := by
  apply force_prices (levels := levels) (peak := 899) (menu := menu k)
    (ask := ask) (by decide) _ _ (fun t _ => (ask_spec t).2.2) valid lim
  · intro os enum top bound
    have check := of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp search k hk) os enum)
    change minimumCost k ≤ cost (fun t => price 899 os (ask t)) ∧
      (minimumCost k = cost (fun t => price 899 os (ask t)) → os = menu k)
    rw [cost_formula]
    exact check top bound
  · intro x hx
    simp [levels] at hx
    omega
  · exact ⟨41943040,by decide +kernel,rfl⟩

local instance (p q : Margins) : Decidable (Sub p q) := by unfold PilotTwentyFour.Sub; infer_instance

theorem menu_checks : budgets.all (fun k =>
    decide ((menu k).length = k ∧ weighted (price 899 (menu k)) = minimumCost k) &&
    levels.all (fun x => let y := price 899 (menu k) x; decide
      (y ∈ menu k ∧ slots grid0 (shape y) = y ∧ Sub (shape x) (shape y)))) := by
  decide +kernel

theorem menu_spec {k : Nat} (hk : k ∈ budgets) :
    (menu k).length = k ∧ weighted (price 899 (menu k)) = minimumCost k ∧
    ∀ x ∈ levels, let y := price 899 (menu k) x
                 y ∈ menu k ∧ slots grid0 (shape y) = y ∧ Sub (shape x) (shape y) := by
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp menu_checks k hk)
  obtain ⟨len,val⟩ := of_decide_eq_true h
  exact ⟨len,val,fun x hx => of_decide_eq_true (List.all_eq_true.mp g x hx)⟩

theorem first_four : endpoints.filter (fun t => charge 5 t != ask t) =
    [33570816,33587200,33603584,33619968] ∧
    (endpoints.take 4).all (fun t => ask t == 756 && charge 5 t == 783) ∧
    433086 - 432978 = 4 * (783 - 756) := by decide +kernel

end AtlasFrontier.PilotForty
