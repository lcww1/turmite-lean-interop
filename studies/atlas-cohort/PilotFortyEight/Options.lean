import PilotFortyEight.Offsets

/-! For budgets one through five the same unique price menu works for
all offsets. At budget six, some offsets never request 930, so uniqueness
of the *listed menu* would be false. Pointwise minimality still gives
a unique price sequence. -/
namespace AtlasFrontier.PilotFortyEight
open PilotSixteen (Margins)
open PilotTwentyFour (Sub slots)
open PilotThirtyTwo (choices)
open PilotForty (price force_prices tight_sum)
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def small := [1,2,3,4,5]
def budgets := [1,2,3,4,5,6]
def menu (k : Nat) :=
  if k = 1 then [1056] else if k = 2 then [961,1056] else if k = 3 then [961,1024,1056]
  else if k = 4 then [899,961,1024,1056] else if k = 5 then [899,961,992,1024,1056] else levels
def charge (k t : Nat) := price 1056 (menu k) (ask t)
def minimumCost (d k : Nat) := weighted (bucket d) (price 1056 (menu k))

theorem charge_cost {d : Nat} (hd : Offset d) (k : Nat) :
    cost d (charge k) = minimumCost d k := cost_formula hd _

theorem charge_six (t : Nat) : charge 6 t = ask t := by
  have check : levels.all (fun x => decide (price 1056 (menu 6) x = x)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check _ (ask_spec t).2.2)

theorem cost_six {d : Nat} (hd : Offset d) : cost d ask = minimumCost d 6 := by
  rw [← funext charge_six]
  exact charge_cost hd 6

theorem search : cuts.all (fun s => small.all (fun k => (choices levels).all (fun os => decide
    (1056 ∈ os → os.length ≤ k →
      weighted s (price 1056 (menu k)) ≤ weighted s (price 1056 os) ∧
      (weighted s (price 1056 (menu k)) = weighted s (price 1056 os) → os = menu k))))) := by
  decide +kernel

theorem numeric {k d : Nat} (hk : k ∈ budgets) (hd : Offset d)
    {p : Nat → Nat} {ns : List Nat}
    (valid : ∀ t ∈ endpoints d, p t ∈ ns ∧ ask t ≤ p t) (lim : ns.length ≤ k) :
    minimumCost d k ≤ cost d p ∧
    (cost d p = minimumCost d k → ∀ t ∈ endpoints d, p t = charge k t) := by
  by_cases full : k = 6
  · subst k
    rw [← cost_six hd]
    obtain ⟨lo,unique⟩ := tight_sum (p := ask) (q := p) (ts := endpoints d)
      (fun t ht => (valid t ht).2)
    exact ⟨lo, fun h t ht => (unique h.symm t ht).symm.trans (charge_six t).symm⟩
  have hs : k ∈ small := by simp [budgets] at hk; simp [small]; omega
  apply force_prices (levels := levels) (peak := 1056) (menu := menu k)
    (ask := ask) (by decide) _ _ (fun t _ => (ask_spec t).2.2) valid lim
  · intro os enum top bound
    have table := List.all_eq_true.mp search _ (bucket_mem d)
    have check := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table k hs) os enum)
    change minimumCost d k ≤ cost d (fun t => price 1056 os (ask t)) ∧
      (minimumCost d k = cost d (fun t => price 1056 os (ask t)) → os = menu k)
    rw [cost_formula hd]
    exact check top bound
  · intro x hx
    simp [levels] at hx
    omega
  · refine ⟨sample d 511,sample_mem _ (by decide),?_⟩
    unfold ask sample
    repeat' first | rfl | omega | split

local instance (p q : Margins) : Decidable (Sub p q) := by unfold PilotTwentyFour.Sub; infer_instance

theorem menu_checks : budgets.all (fun k =>
    decide ((menu k).length = k) &&
    levels.all (fun x => let y := price 1056 (menu k) x; decide
      (y ∈ menu k ∧ slots grid0 (shape y) = y ∧ Sub (shape x) (shape y)))) := by
  decide +kernel

theorem menu_spec {k : Nat} (hk : k ∈ budgets) :
    (menu k).length = k ∧ ∀ x ∈ levels, let y := price 1056 (menu k) x
      y ∈ menu k ∧ slots grid0 (shape y) = y ∧ Sub (shape x) (shape y) := by
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp menu_checks k hk)
  exact ⟨of_decide_eq_true h,fun x hx => of_decide_eq_true (List.all_eq_true.mp g x hx)⟩

theorem optima : cuts.map (fun d => budgets.map (minimumCost d)) =
    [[540672,521862,512614,509762,507810,507779],
     [540672,521957,512677,509825,507841,507810],
     [540672,521957,512677,509825,507841,507841],
     [540672,521957,512709,509857,507873,507873],
     [540672,521957,512709,509857,507905,507905],
     [540672,521957,512709,509919,507967,507936]] := by decide +kernel

end AtlasFrontier.PilotFortyEight
