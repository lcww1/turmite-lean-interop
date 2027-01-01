import PilotSixtyFour.Offsets

/-! At three rectangles the omitted demand is determined by its cost
of promotion. Only the two smallest budgets need a finite menu search. -/
namespace AtlasFrontier.PilotSixtyFour
open PilotSixteen (Margins)
open PilotTwentyFour (Sub slots)
open PilotThirtyTwo (choices)
open PilotForty (price force_prices tight_sum)
open ThreeLevels (fee total raiseTo)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def small := [1,2]
def budgets := [1,2,3,4]
def menu (k : Nat) :=
  if k = 1 then [1225] else if k = 2 then [1156,1225]
  else if k = 3 then [1122,1156,1225] else levels
def charge (k t : Nat) := price 1225 (menu k) (ask t)
def minimumCost (d k : Nat) := weighted (bucket d) (price 1225 (menu k))

theorem peak (d : Nat) : ∃ t ∈ endpoints d, ask t = 1225 := by
  refine ⟨sample d 511,sample_mem _ (by decide),?_⟩
  unfold ask sample
  repeat' first | rfl | omega | split

theorem charge_cost {d : Nat} (hd : Offset d) (k : Nat) :
    cost d (charge k) = minimumCost d k := cost_formula hd _

theorem charge_four (t : Nat) : charge 4 t = ask t := by
  have table : levels.all (fun x => decide (price 1225 (menu 4) x = x)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp table _ (ask_spec t).2.2)

theorem cost_four {d : Nat} (hd : Offset d) : cost d ask = minimumCost d 4 := by
  rw [← funext charge_four]
  exact charge_cost hd 4

def nextLevel (x : Nat) := if x = 1122 then 1156 else if x = 1156 then 1190 else 1225

theorem ladder : OneOmission.Ladder levels 1225 nextLevel := by
  refine ⟨by decide,?_,?_⟩
  · intro x hx
    simp [levels] at hx
    omega
  intro x hx ne
  simp [levels] at hx
  have h : x = 1122 ∨ x = 1156 ∨ x = 1190 := by omega
  rcases h with rfl | rfl | rfl
  all_goals
    refine ⟨by decide,by decide,?_⟩
    intro y hy gt
    simp [levels] at hy
    simp [nextLevel]
    omega

theorem cheapest {d : Nat} (hd : Offset d) (x : Nat) (hx : x ∈ levels) (ne : x ≠ 1225) :
    fee (endpoints d) ask 1190 1225 ≤ fee (endpoints d) ask x (nextLevel x) ∧
    (fee (endpoints d) ask x (nextLevel x) = fee (endpoints d) ask 1190 1225 → x = 1190) := by
  obtain ⟨a,b,c⟩ := fees hd
  have gaps : (row (bucket d)).c * 35 < (row (bucket d)).a * 34 ∧
      (row (bucket d)).c * 35 < (row (bucket d)).b * 34 := by
    have h := bucket_mem d
    simp [cuts] at h
    rcases h with t | t | t | t <;> rw [t] <;> decide
  simp [levels] at hx
  have h : x = 1122 ∨ x = 1156 ∨ x = 1190 := by omega
  rcases h with rfl | rfl | rfl
  · rw [show nextLevel 1122 = 1156 by rfl,a,c]
    omega
  · rw [show nextLevel 1156 = 1190 by rfl,b,c]
    omega
  · exact ⟨Nat.le_refl _,fun _ => rfl⟩

theorem charge_three (t : Nat) : charge 3 t = raiseTo 1190 1225 ask t := by
  have h := (ask_spec t).2.2
  simp [levels] at h
  unfold charge raiseTo
  rcases h with eq | eq | eq | eq <;> rw [eq] <;> decide

theorem three {d : Nat} (hd : Offset d) {p : Nat → Nat} {ns : List Nat}
    (valid : ∀ t ∈ endpoints d, p t ∈ ns ∧ ask t ≤ p t) (lim : ns.length ≤ 3) :
    minimumCost d 3 ≤ cost d p ∧
    (cost d p = minimumCost d 3 → ∀ t ∈ endpoints d, p t = charge 3 t) := by
  obtain ⟨⟨_,price_eq⟩,all⟩ := OneOmission.optimal ladder (fun t _ => (ask_spec t).2.2)
    (peak d) (a := 1190) (by decide) (by decide) (fun x hx ne => (cheapest hd x hx ne).1)
  have best : minimumCost d 3 =
      total (endpoints d) ask + fee (endpoints d) ask 1190 (nextLevel 1190) := by
    rw [← charge_cost hd,funext charge_three]
    exact price_eq
  rw [best]
  obtain ⟨lo,eq⟩ := all p ⟨ns,show ns.length < 4 by omega,valid⟩
  refine ⟨lo,?_⟩
  intro opt t ht
  obtain ⟨x,hx,ne,h,same⟩ := eq.mp opt
  have ex := (cheapest hd x hx ne).2 h
  subst x
  exact (same t ht).trans (charge_three t).symm

theorem search : cuts.all (fun s => small.all (fun k => (choices levels).all (fun os => decide
    (1225 ∈ os → os.length ≤ k →
      weighted s (price 1225 (menu k)) ≤ weighted s (price 1225 os) ∧
      (weighted s (price 1225 (menu k)) = weighted s (price 1225 os) → os = menu k))))) := by
  decide +kernel

theorem numeric {k d : Nat} (hk : k ∈ budgets) (hd : Offset d)
    {p : Nat → Nat} {ns : List Nat}
    (valid : ∀ t ∈ endpoints d, p t ∈ ns ∧ ask t ≤ p t) (lim : ns.length ≤ k) :
    minimumCost d k ≤ cost d p ∧
    (cost d p = minimumCost d k → ∀ t ∈ endpoints d, p t = charge k t) := by
  by_cases full : k = 4
  · subst k
    rw [← cost_four hd]
    obtain ⟨lo,unique⟩ := tight_sum (p := ask) (q := p) (ts := endpoints d)
      (fun t ht => (valid t ht).2)
    exact ⟨lo, fun h t ht => (unique h.symm t ht).symm.trans (charge_four t).symm⟩
  by_cases almost : k = 3
  · subst k
    exact three hd valid lim
  have hs : k ∈ small := by simp [budgets] at hk; simp [small]; omega
  apply force_prices (levels := levels) (peak := 1225) (menu := menu k)
    (ask := ask) (by decide) ladder.upper (peak d) (fun t _ => (ask_spec t).2.2) valid lim
  intro os enum top bound
  have table := List.all_eq_true.mp search _ (bucket_mem d)
  have check := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table k hs) os enum)
  change minimumCost d k ≤ cost d (fun t => price 1225 os (ask t)) ∧
    (minimumCost d k = cost d (fun t => price 1225 os (ask t)) → os = menu k)
  rw [cost_formula hd]
  exact check top bound

local instance (p q : Margins) : Decidable (Sub p q) := by unfold PilotTwentyFour.Sub; infer_instance

theorem menu_checks : budgets.all (fun k =>
    decide ((menu k).length = k) &&
    levels.all (fun x => let y := price 1225 (menu k) x; decide
      (y ∈ menu k ∧ slots grid0 (shape y) = y ∧ Sub (shape x) (shape y)))) := by
  decide +kernel

theorem menu_spec {k : Nat} (hk : k ∈ budgets) :
    (menu k).length = k ∧ ∀ t, charge k t ∈ menu k ∧
        slots grid0 (shape (charge k t)) = charge k t ∧ Sub (shape (ask t)) (shape (charge k t)) := by
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp menu_checks k hk)
  exact ⟨of_decide_eq_true h,fun t => of_decide_eq_true (List.all_eq_true.mp g _ (ask_spec t).2.2)⟩

theorem optima : cuts.map (fun d => budgets.map (minimumCost d)) =
    [[627200,609605,608007,607272],[627200,609605,608007,607307],
     [627200,609605,608041,607341],[627200,609674,608110,607375]] := by decide +kernel

end AtlasFrontier.PilotSixtyFour
