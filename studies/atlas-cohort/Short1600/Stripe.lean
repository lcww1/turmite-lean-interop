import Short1600.Pairs

/-! The entire downstream profile for LLRL. Each diagonal has one palette,
although in five of them the number of visits alternates along the line. -/
namespace AtlasFrontier.Short1600.Stripe
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Spatial.LLRL
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- Even and odd columns on the diagonal with y − x = d. -/
def visits (x d : Int) : Nat :=
  if d = 91 then 1 else if d = 92 then 3 else if d = 93 then 7 else
  if d = 94 then 11 else if d = 95 then (if x%2 = 0 then 16 else 17) else
  if d = 96 then (if x%2 = 0 then 17 else 20) else
  if d = 97 then (if x%2 = 0 then 14 else 12) else
  if d = 98 then (if x%2 = 0 then 12 else 9) else
  if d = 99 then (if x%2 = 0 then 8 else 9) else
  if d = 100 then 5 else if d = 101 then 2 else 0

def palette (d : Int) : List Nat :=
  if d = 91 then [0,1,3] else if d = 101 then [0,3] else
  if 92 ≤ d ∧ d ≤ 100 then [0] else [0,1,2,3]

private theorem finite :
    ((List.range 4).all fun i => (List.range 11).all fun j =>
      let d := (j:Int)+91
      let n := visits i d
      decide ((((i:Int),(i:Int)+d),n) ∈ table ∧ Short19.phases word n 0 = palette d)) = true :=
  by decide +kernel

private theorem check (i d : Int) (hi : 0 ≤ i ∧ i < 4) :
    cycle.keys.count (i,i+d) = visits i d ∧
    Short19.phases word (visits i d) 0 = palette d := by
  by_cases inside : 91 ≤ d ∧ d ≤ 101
  · have e := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp finite i.toNat (List.mem_range.mpr (by omega)))
        (d-91).toNat (List.mem_range.mpr (by omega)))
    have back : ((d-91).toNat : Int)+91 = d := by omega
    simp only [back,Int.toNat_of_nonneg hi.1] at e
    have h := census.count (x:=((i,i+d),visits i d)) e.1
    exact ⟨h,e.2⟩
  have absent : (i,i+d) ∉ cycle.keys := by
    intro h
    obtain ⟨r,mem,eq⟩ := census.row h
    have bounded : (table.all fun s =>
        decide (91 ≤ s.1.2-s.1.1 ∧ s.1.2-s.1.1 ≤ 101)) = true := by decide +kernel
    have bound := of_decide_eq_true (List.all_eq_true.mp bounded r mem)
    rw [eq] at bound
    apply inside
    change 91 ≤ i+d-i ∧ i+d-i ≤ 101 at bound
    omega
  have zero : visits i d = 0 := by
    unfold visits
    repeat first | omega | split
  have free : palette d = [0,1,2,3] := by
    unfold palette
    repeat first | rfl | omega | split
  rw [List.count_eq_zero_of_not_mem absent,zero,free]
  decide +kernel

theorem cells (x y : Int) :
    amount cycle (x,y) = visits x (y-x) ∧ choices cycle (x,y) = palette (y-x) := by
  have rep : driftKey cycle.v (x,y) = (x%4,x%4+(y-x)) := by
    change driftKey (4,4) (x,y) = _
    simp [driftKey,copyIndex]
    <;> omega
  have eq : visits (x%4) (y-x) = visits x (y-x) := by
    have e : x%4%2 = x%2 := by omega
    simp only [visits,e]
  have h := check (x%4) (y-x) (by omega)
  rw [choices,amount,rep,h.1]
  exact ⟨eq,h.2⟩

theorem law :
    ∃ N : Nat, ∀ x y : Int, (N:Int) ≤ x →
      (∀ j, Seen word (x,y) j ↔ j < visits x (y-x)) ∧
      (∀ a, Available word (x,y) a ↔ a ∈ palette (y-x)) ∧
      (Fixed word (x,y) ↔ 92 ≤ y-x ∧ y-x ≤ 100) := by
  have down : Down cycle.v Spatial.LLRL.step := by unfold Down; decide
  obtain ⟨N,stable⟩ := eventual cycle down
  refine ⟨N,fun x y high => ?_⟩
  obtain ⟨a,b,c⟩ := stable (x,y) (by simpa [beyond,Spatial.LLRL.step] using high)
  obtain ⟨e,f⟩ := cells x y
  rw [e] at a
  rw [f] at b
  refine ⟨a,b,c.trans ?_⟩
  rw [forced,f]
  by_cases h : y-x = 91
  · simp [palette,h]
  by_cases k : y-x = 101
  · simp [palette,k]
  by_cases b : 92 ≤ y-x ∧ y-x ≤ 100 <;> simp [palette,h,k,b]

end AtlasFrontier.Short1600.Stripe
