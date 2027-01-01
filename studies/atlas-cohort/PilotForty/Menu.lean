import PilotThirtyTwo.Options

/-! Finite capacity optimization for arbitrary lists of requests.
The previous pilot supplies the subset enumeration. Here the upper
endpoint and all demand levels are parameters, and equality forces the
entire price sequence when the minimizing reduced menu is unique. -/
namespace AtlasFrontier.PilotForty
open PilotThirtyTwo (choices filter_mem_choices)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option Elab.async false

/-- A capacity is rounded to the greatest demand it can meet. -/
def down : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, c => if x ≤ c then max x (down xs c) else down xs c

theorem down_le (ns : List Nat) (c : Nat) : down ns c ≤ c := by
  induction ns with
  | nil => exact Nat.zero_le _
  | cons n ns ih => rw [down]; split <;> omega

theorem down_source (ns : List Nat) (c : Nat) :
    down ns c = 0 ∨ down ns c ∈ ns := by
  induction ns with
  | nil => exact Or.inl rfl
  | cons n ns ih =>
    rw [down]
    by_cases use : n ≤ c ∧ down ns c ≤ n
    · rw [ite_eq_left use.1,Nat.max_eq_left use.2]
      exact Or.inr List.mem_cons_self
    · have same : (if n ≤ c then max n (down ns c) else down ns c) = down ns c := by
        split <;> omega
      rw [same]
      exact ih.imp_right (List.mem_cons_of_mem _)

theorem down_mem {x c : Nat} {ns : List Nat} (hx : x ∈ ns) (h : x ≤ c) :
    x ≤ down ns c ∧ down ns c ∈ ns := by
  have lo : x ≤ down ns c := by
    induction ns with
    | nil => simp at hx
    | cons n ns ih =>
      rw [down]
      rcases List.mem_cons.mp hx with rfl | tail
      · rw [ite_eq_left h]
        omega
      · have := ih tail
        split <;> omega
  refine ⟨lo,?_⟩
  rcases down_source ns c with zero | mem
  · rwa [show down ns c = x by omega]
  · exact mem

/-- With the peak demand always available, the cheapest covering offer. -/
def price (peak : Nat) : List Nat → Nat → Nat
  | [], _ => peak
  | n :: ns, x => if x ≤ n then min n (price peak ns x) else price peak ns x

theorem price_le (peak : Nat) {x a : Nat} {ns : List Nat} (ha : a ∈ ns) (h : x ≤ a) :
    price peak ns x ≤ a := by
  induction ns with
  | nil => simp at ha
  | cons n ns ih =>
    rw [price]
    rcases List.mem_cons.mp ha with rfl | ht
    · rw [ite_eq_left h]
      exact Nat.min_le_left _ _
    · have := ih ht
      split <;> omega

theorem tight_sum {p q : Nat → Nat} {ts : List Nat}
    (h : ∀ t ∈ ts, p t ≤ q t) :
    (ts.map p).sum ≤ (ts.map q).sum ∧
    ((ts.map p).sum = (ts.map q).sum → ∀ t ∈ ts, p t = q t) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨le,eq⟩ := ih (fun i hi => h i (List.mem_cons_of_mem t hi))
    have head := h t List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]
    refine ⟨Nat.add_le_add head le,?_⟩
    intro same i hi
    rcases List.mem_cons.mp hi with rfl | tail
    · omega
    · exact eq (by omega) i tail

/-- Reduce any feasible menu to equally many or fewer demand levels.
The reduced prices need only be lower bounds on physical frame costs. -/
theorem reduce_menu {levels ts offered : List Nat} {peak : Nat} {ask p : Nat → Nat}
    (uniq : levels.Nodup) (upper : ∀ x ∈ levels, x ≤ peak)
    (hit : ∃ t ∈ ts, ask t = peak) (levels_ok : ∀ t ∈ ts, ask t ∈ levels)
    (valid : ∀ t ∈ ts, p t ∈ offered ∧ ask t ≤ p t) :
    ∃ os ∈ choices levels, peak ∈ os ∧ os.length ≤ offered.length ∧
      ∀ t ∈ ts, price peak os (ask t) ≤ p t := by
  let reduced := offered.map (down levels)
  let os := levels.filter (fun x => decide (x ∈ reduced))
  have mem (x : Nat) : x ∈ os ↔ x ∈ levels ∧ x ∈ reduced := by simp [os]
  have cover (t : Nat) (ht : t ∈ ts) :
      ask t ≤ down levels (p t) ∧ down levels (p t) ∈ os := by
    obtain ⟨hp,h⟩ := valid t ht
    obtain ⟨le,here⟩ := down_mem (levels_ok t ht) h
    exact ⟨le,(mem _).mpr ⟨here,List.mem_map_of_mem hp⟩⟩
  refine ⟨os,filter_mem_choices _ _,?_,?_,?_⟩
  · obtain ⟨t,ht,top⟩ := hit
    obtain ⟨le,here⟩ := cover t ht
    have hi := upper _ ((mem _).mp here).1
    rwa [show down levels (p t) = peak by omega] at here
  · have h : os.length ≤ reduced.length :=
      List.Nodup.length_le_of_subset (uniq.filter _) (fun x hx => ((mem x).mp hx).2)
    simpa [reduced] using h
  · intro t ht
    obtain ⟨le,here⟩ := cover t ht
    exact Nat.le_trans (price_le _ here le) (down_le _ _)

/-- A unique minimizing menu among subsets forces every endpoint price
even when arbitrary physical capacities are allowed. -/
theorem force_prices {levels ts offered menu : List Nat} {peak best k : Nat}
    {ask p : Nat → Nat}
    (uniq : levels.Nodup) (upper : ∀ x ∈ levels, x ≤ peak)
    (hit : ∃ t ∈ ts, ask t = peak) (levels_ok : ∀ t ∈ ts, ask t ∈ levels)
    (valid : ∀ t ∈ ts, p t ∈ offered ∧ ask t ≤ p t) (lim : offered.length ≤ k)
    (search : ∀ os ∈ choices levels, peak ∈ os → os.length ≤ k →
      let v := (ts.map (fun t => price peak os (ask t))).sum
      best ≤ v ∧ (best = v → os = menu)) :
    best ≤ (ts.map p).sum ∧
    ((ts.map p).sum = best → ∀ t ∈ ts, p t = price peak menu (ask t)) := by
  obtain ⟨os,enum,top,bound,cover⟩ := reduce_menu uniq upper hit levels_ok valid
  obtain ⟨lo,eq⟩ := search os enum top (Nat.le_trans bound lim)
  obtain ⟨hi,all⟩ := tight_sum (p := fun t => price peak os (ask t)) cover
  refine ⟨Nat.le_trans lo hi,?_⟩
  intro same t ht
  have prices := all (by omega) t ht
  rw [← eq (by omega)]
  exact prices.symm

end AtlasFrontier.PilotForty
