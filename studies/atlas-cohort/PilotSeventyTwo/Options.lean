import PilotSeventyTwo.Offsets

/-! For two rectangles maximize the saving from the lower capacity.
For three minimize the cost of one omission. Both arguments allow
arbitrary capacities before identifying the unique optimal prices. -/
namespace AtlasFrontier.PilotSeventyTwo
open PilotSixteen (Margins)
open PilotTwentyFour (Sub slots)
open TwoCapacities (assign saving)
open PilotForty (price tight_sum)
open ThreeLevels (fee total raiseTo)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def budgets := [1,2,3,4]
def menu (k : Nat) :=
  if k = 1 then [1332] else if k = 2 then [1225,1332]
  else if k = 3 then [1225,1296,1332] else levels
def charge (k t : Nat) := price 1332 (menu k) (ask t)
def minimumCost (d k : Nat) := weighted (bucket d) (price 1332 (menu k))

theorem peak (d : Nat) : ∃ t ∈ endpoints d, ask t = 1332 := by
  refine ⟨sample d 511,sample_mem _ (by decide),?_⟩
  unfold ask sample
  repeat' first | rfl | omega | split

theorem charge_cost {d : Nat} (hd : Offset d) (k : Nat) :
    cost d (charge k) = minimumCost d k := cost_formula hd _

theorem charge_four (t : Nat) : charge 4 t = ask t := by
  have table : levels.all (fun x => decide (price 1332 (menu 4) x = x)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp table _ (ask_spec t).2.2)

theorem cost_four {d : Nat} (hd : Offset d) : cost d ask = minimumCost d 4 := by
  rw [← funext charge_four]
  exact charge_cost hd 4

def nextLevel (x : Nat) := if x = 1225 then 1260 else if x = 1260 then 1296 else 1332

theorem ladder : OneOmission.Ladder levels 1332 nextLevel := by
  refine ⟨by decide,?_,?_⟩
  · intro x hx
    simp [levels] at hx
    omega
  intro x hx ne
  simp [levels] at hx
  have h : x = 1225 ∨ x = 1260 ∨ x = 1296 := by omega
  rcases h with rfl | rfl | rfl
  all_goals
    refine ⟨by decide,by decide,?_⟩
    intro y hy gt
    simp [levels] at hy
    simp [nextLevel]
    omega

theorem cheapest {d : Nat} (hd : Offset d) (x : Nat) (hx : x ∈ levels) (ne : x ≠ 1332) :
    fee (endpoints d) ask 1260 1296 ≤ fee (endpoints d) ask x (nextLevel x) ∧
    (fee (endpoints d) ask x (nextLevel x) = fee (endpoints d) ask 1260 1296 → x = 1260) := by
  obtain ⟨a,b,c⟩ := fees hd
  have gaps : (row (bucket d)).b * 36 < (row (bucket d)).a * 35 ∧
      (row (bucket d)).b * 36 < (row (bucket d)).c * 36 := by
    have h := bucket_mem d
    simp [cuts] at h
    rcases h with t | t | t | t <;> rw [t] <;> decide
  simp [levels] at hx
  have h : x = 1225 ∨ x = 1260 ∨ x = 1296 := by omega
  rcases h with rfl | rfl | rfl
  · rw [show nextLevel 1225 = 1260 by rfl,a,b]
    omega
  · exact ⟨Nat.le_refl _,fun _ => rfl⟩
  · rw [show nextLevel 1296 = 1332 by rfl,c,b]
    omega

theorem charge_three (t : Nat) : charge 3 t = raiseTo 1260 1296 ask t := by
  have h := (ask_spec t).2.2
  simp [levels] at h
  unfold charge raiseTo
  rcases h with eq | eq | eq | eq <;> rw [eq] <;> decide

theorem three {d : Nat} (hd : Offset d) {p : Nat → Nat} {ns : List Nat}
    (valid : ∀ t ∈ endpoints d, p t ∈ ns ∧ ask t ≤ p t) (lim : ns.length ≤ 3) :
    minimumCost d 3 ≤ cost d p ∧
    (cost d p = minimumCost d 3 → ∀ t ∈ endpoints d, p t = charge 3 t) := by
  obtain ⟨⟨_,price_eq⟩,all⟩ := OneOmission.optimal ladder (fun t _ => (ask_spec t).2.2)
    (peak d) (a := 1260) (by decide) (by decide) (fun x hx ne => (cheapest hd x hx ne).1)
  have best : minimumCost d 3 =
      total (endpoints d) ask + fee (endpoints d) ask 1260 (nextLevel 1260) := by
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

theorem charge_two (t : Nat) : charge 2 t = assign 1225 1332 ask t := by
  have h := (ask_spec t).2.2
  simp [levels] at h
  unfold charge assign
  rcases h with eq | eq | eq | eq <;> rw [eq] <;> decide

theorem savings : cuts.all (fun s => levels.all (fun x => decide
    (saving (endpoints s) ask x 1332 ≤ saving (endpoints s) ask 1225 1332 ∧
      (saving (endpoints s) ask x 1332 = saving (endpoints s) ask 1225 1332 → x = 1225)))) := by
  decide +kernel

theorem most {d : Nat} (hd : Offset d) (x : Nat) (hx : x ∈ levels) :
    saving (endpoints d) ask x 1332 ≤ saving (endpoints d) ask 1225 1332 ∧
    (saving (endpoints d) ask x 1332 = saving (endpoints d) ask 1225 1332 → x = 1225) := by
  unfold saving
  rw [same hd]
  have table := List.all_eq_true.mp savings _ (bucket_mem d)
  exact of_decide_eq_true (List.all_eq_true.mp table _ hx)

theorem two {d : Nat} (hd : Offset d) {p : Nat → Nat} {ns : List Nat}
    (valid : ∀ t ∈ endpoints d, p t ∈ ns ∧ ask t ≤ p t) (lim : ns.length ≤ 2) :
    minimumCost d 2 ≤ cost d p ∧
    (cost d p = minimumCost d 2 → ∀ t ∈ endpoints d, p t = charge 2 t) := by
  have opt := TwoCapacities.optimal ladder.upper (fun t _ => (ask_spec t).2.2)
    (peak d) (a := 1225) (by decide) (fun x hx => (most hd x hx).1)
  obtain ⟨lo,eq⟩ := opt.2 p ⟨ns,lim,valid⟩
  rw [← charge_cost hd,funext charge_two]
  refine ⟨lo,?_⟩
  intro h t ht
  obtain ⟨x,hx,same,use⟩ := eq.mp h
  have ex := (most hd x hx).2 same
  subst x
  exact use t ht

theorem one {d : Nat} (hd : Offset d) {p : Nat → Nat} {ns : List Nat}
    (valid : ∀ t ∈ endpoints d, p t ∈ ns ∧ ask t ≤ p t) (lim : ns.length ≤ 1) :
    minimumCost d 1 ≤ cost d p ∧
    (cost d p = minimumCost d 1 → ∀ t ∈ endpoints d, p t = charge 1 t) := by
  obtain ⟨j,hj,top⟩ := peak d
  obtain ⟨member,hi⟩ := valid j hj
  have low (t : Nat) (ht : t ∈ endpoints d) : charge 1 t ≤ p t := by
    have here := (valid _ ht).1
    have eq : p j = p t := by
      match ns with
      | [] | [_] | _::_::_ => simp at member here lim <;> omega
    have demand := ladder.upper _ (ask_spec t).2.2
    change price 1332 [1332] (ask t) ≤ p t
    rw [price,ite_eq_left demand,price,Nat.min_self]
    omega
  rw [← charge_cost hd]
  obtain ⟨le,eq⟩ := tight_sum low
  exact ⟨le,fun h t ht => (eq h.symm t ht).symm⟩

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
  have hs : k = 1 ∨ k = 2 := by simp [budgets] at hk; omega
  rcases hs with rfl | rfl
  · exact one hd valid lim
  · exact two hd valid lim

local instance (p q : Margins) : Decidable (Sub p q) := by unfold PilotTwentyFour.Sub; infer_instance

theorem menu_checks : budgets.all (fun k =>
    decide ((menu k).length = k) &&
    levels.all (fun x => let y := price 1332 (menu k) x; decide
      (y ∈ menu k ∧ slots grid0 (shape y) = y ∧ Sub (shape x) (shape y)))) := by
  decide +kernel

theorem menu_spec {k : Nat} (hk : k ∈ budgets) :
    (menu k).length = k ∧ ∀ t, charge k t ∈ menu k ∧
        slots grid0 (shape (charge k t)) = charge k t ∧ Sub (shape (ask t)) (shape (charge k t)) := by
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp menu_checks k hk)
  exact ⟨of_decide_eq_true h,fun t => of_decide_eq_true (List.all_eq_true.mp g _ (ask_spec t).2.2)⟩

theorem optima : cuts.map (fun d => budgets.map (minimumCost d)) =
    [[681984,645390,639738,637614],[681984,645497,639809,637649],
     [681984,645497,639845,637685],[681984,645497,639845,637721]] := by decide +kernel

end AtlasFrontier.PilotSeventyTwo
