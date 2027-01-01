import PilotThirtyTwo.Plans

/-! A finite search suffices even if capacities are arbitrary naturals.
Round each offered capacity down to a demand level, discard duplicates,
and pay the least covering price for each request. -/
namespace AtlasFrontier.PilotThirtyTwo
open PilotSixteen (Margins)
open PilotTwentyFour (Sub slots)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

def choices : List Nat → List (List Nat)
  | [] => [[]]
  | n :: ns => let cs := choices ns; cs ++ cs.map (n :: ·)

theorem filter_mem_choices (ns : List Nat) (f : Nat → Bool) : ns.filter f ∈ choices ns := by
  induction ns with
  | nil => simp [choices]
  | cons n ns ih =>
    rw [List.filter_cons,choices]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

def down (c : Nat) := if c < 650 then 625 else if c < 676 then 650
  else if c < 702 then 676 else if c < 729 then 702 else if c < 756 then 729 else 756

theorem round {x c : Nat} (hx : x ∈ levels) (h : x ≤ c) :
    x ≤ down c ∧ down c ≤ c ∧ down c ∈ levels := by
  simp [levels] at hx ⊢
  unfold down
  repeat' first | omega | split

def selected (ns : List Nat) := levels.filter (fun k => decide (k ∈ ns))

theorem mem_selected {n : Nat} {ns : List Nat} :
    n ∈ selected ns ↔ n ∈ levels ∧ n ∈ ns := by simp [selected]

theorem selected_length (ns : List Nat) : (selected ns).length ≤ ns.length := by
  have h : levels.Nodup := by decide
  exact List.Nodup.length_le_of_subset (h.filter _) (fun _ hn => (mem_selected.mp hn).2)

/-- Every admissible reduced list includes the largest demand, 756. -/
def price : List Nat → Nat → Nat
  | [], _ => 756
  | n :: ns, x => if x ≤ n then min n (price ns x) else price ns x

theorem price_le {x a : Nat} {ns : List Nat} (ha : a ∈ ns) (h : x ≤ a) :
    price ns x ≤ a := by
  induction ns with
  | nil => simp at ha
  | cons n ns ih =>
    rw [price]
    rcases List.mem_cons.mp ha with rfl | ht
    · rw [ite_eq_left h]
      exact Nat.min_le_left _ _
    · have := ih ht
      split <;> omega

/-- For k positive, the optimum with at most k different rectangles. -/
def minimumCost (k : Nat) :=
  if k = 1 then 387072 else if k = 2 then 367092 else if k = 3 then 357698
  else if k = 4 then 354836 else if k = 5 then 352704 else 352496

theorem cost_anti {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    minimumCost b ≤ minimumCost a := by
  unfold minimumCost
  repeat' first | omega | split

theorem search : (choices levels).all (fun os => decide
    (756 ∈ os → minimumCost os.length ≤ weighted (price os))) := by decide +kernel

theorem numeric_lower {p : Nat → Nat} {ns : List Nat}
    (valid : ∀ t ∈ endpoints, p t ∈ ns ∧ ask t ≤ p t) :
    minimumCost ns.length ≤ cost p := by
  let os := selected (ns.map down)
  have cover (t : Nat) (ht : t ∈ endpoints) : down (p t) ∈ os ∧
      ask t ≤ down (p t) ∧ down (p t) ≤ p t := by
    obtain ⟨hp,h⟩ := valid t ht
    obtain ⟨lo,hi,mem⟩ := round (ask_spec t).2.2 h
    exact ⟨mem_selected.mpr ⟨mem,List.mem_map_of_mem hp⟩,lo,hi⟩
  have largest : 756 ∈ os := by
    obtain ⟨mem,le,_⟩ := cover 33554432 (by decide +kernel)
    change 756 ≤ down _ at le
    have hv := (mem_selected.mp mem).1
    simp [levels] at hv
    rwa [show down (p 33554432) = 756 by omega] at mem
  have pos : 1 ≤ os.length := List.length_pos_of_mem largest
  have lim : os.length ≤ ns.length := by simpa using selected_length (ns.map down)
  have enum : os ∈ choices levels := filter_mem_choices _ _
  calc
    minimumCost ns.length ≤ minimumCost os.length := cost_anti pos lim
    _ ≤ weighted (price os) := of_decide_eq_true (List.all_eq_true.mp search os enum) largest
    _ = cost (fun t => price os (ask t)) := (cost_formula _).symm
    _ ≤ cost p := cost_mono fun t ht => by
      obtain ⟨mem,lo,hi⟩ := cover t ht
      exact Nat.le_trans (price_le mem lo) hi

def menu (k : Nat) :=
  if k = 1 then [756] else if k = 2 then [702,756] else if k = 3 then [625,702,756]
  else if k = 4 then [625,702,729,756] else if k = 5 then [625,676,702,729,756] else levels

local instance (p q : Margins) : Decidable (Sub p q) := by unfold PilotTwentyFour.Sub; infer_instance

theorem menu_checks : [1,2,3,4,5,6].all (fun k =>
    decide ((menu k).length = k ∧ weighted (price (menu k)) = minimumCost k) &&
    levels.all (fun x => let y := price (menu k) x; decide
      (y ∈ menu k ∧ slots grid0 (shape y) = y ∧ Sub (shape x) (shape y)))) := by
  decide +kernel

theorem menu_spec {k : Nat} (hk : k ∈ [1,2,3,4,5,6]) :
    (menu k).length = k ∧ weighted (price (menu k)) = minimumCost k ∧
    ∀ x ∈ levels, let y := price (menu k) x
                 y ∈ menu k ∧ slots grid0 (shape y) = y ∧ Sub (shape x) (shape y) := by
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp menu_checks k hk)
  obtain ⟨len,val⟩ := of_decide_eq_true h
  exact ⟨len,val,fun x hx => of_decide_eq_true (List.all_eq_true.mp g x hx)⟩

end AtlasFrontier.PilotThirtyTwo
