import Ten.Census

/-! The rows partition all offsets before the last return. Count each
start once. Copy 0 means the original tight box. -/
namespace AtlasFrontier.Ten
open TurmiteLean
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem coverage : census.flatMap Slice.times = List.range 3096 := by
  decide +kernel

theorem locate {i : Nat} (hi : i < 3096) :
    ∃ s ∈ census, i ∈ s.times ∧ live i = s.ms ∧
      measure (box i) (live i) = s.data ∧ s.data.sizes.sum = s.data.copies.sum := by
  have mem := List.mem_range.mpr hi
  rw [← coverage] at mem
  obtain ⟨s,h,k⟩ := List.mem_flatMap.mp mem
  exact ⟨s,h,k,Slice.correct (List.all_eq_true.mp verified_census s h) k⟩

def weighted (f : Slice → Nat) := (census.map fun s => s.times.length * f s).sum

def overlaps (f : Slice → Nat) := weighted fun s => if 2 ≤ s.ms.length then f s else 0

theorem volumes :
    weighted (fun s => s.ms.length) = 12728 ∧
    weighted (fun s => s.data.sizes.sum) = 359434 ∧
    ([0,1,2].map fun j => weighted fun s => s.data.copies[j]?.getD 0) = [349052,10304,78] ∧
    overlaps (fun _ => 1) = 2538 ∧ overlaps (fun s => s.ms.length) = 12412 ∧
    overlaps (fun s => s.data.sizes.sum) = 358662 ∧
    overlaps (fun s => if s.data.common.isEmpty then 1 else 0) = 764 ∧
    overlaps (fun s => if s.data.common.length = 1 then 1 else 0) = 780 ∧
    overlaps (fun s => if 1 < s.data.common.length then 1 else 0) = 994 := by
  decide +kernel

def emptyAt (i : Nat) : Prop := (266 ≤ i ∧ i < 344) ∨ (716 ≤ i ∧ i < 1204) ∨
  (1232 ≤ i ∧ i < 1298) ∨ (1404 ≤ i ∧ i < 1470) ∨ (1576 ≤ i ∧ i < 1642)

instance (i : Nat) : Decidable (emptyAt i) := by unfold emptyAt; infer_instance

theorem no_cell (i : Nat) :
    (2 ≤ (live i).length ∧ shared (box i) (live i) = []) ↔ emptyAt i := by
  by_cases h : i < 3096
  · have all : (census.all fun s => s.times.all fun t =>
        decide ((2 ≤ s.ms.length ∧ s.data.common = []) ↔ emptyAt t)) = true := by
      decide +kernel
    obtain ⟨s,mem,t,e,data,_⟩ := locate h
    have a := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all _ mem) _ t)
    have common : shared (box i) (live i) = s.data.common := congrArg Counts.common data
    rw [common,e,a]
  rw [ended (by omega)]
  simp [emptyAt];omega

def window (k i : Nat) := 172*k+94 ≤ i ∧ i < 172*k+172

def early : List Nat := [2,3,4]
def peak : List Nat := [5,6,7,8,9,10,11,12,13,14]

/-- The same three lags, then a larger group at the peak. -/
theorem four_windows : ([1,2,3,15].map fun k =>
    let i := 172*k+94
    (live i, measure (box i) (live i))) =
    [(early,⟨[2,3,11],[15,1,0],[]⟩),
     (early,⟨[1,5,11],[17,0,0],[(106,-81)]⟩),
     (early,⟨[1,3,5],[9,0,0],[(108,-79)]⟩),
     (peak,⟨[1,3,5,7,9,11,15,19,23,24],[117,0,0],[(132,-49)]⟩)] := by
  decide +kernel

theorem same_window {k i : Nat} (h : window k i) :
    box i = (102+(k:Int)*2,-87+(k:Int)*2) := by
  unfold window at h
  have div : i / 172 = k := by omega
  have rem : 94 ≤ i%172 := by omega
  simp only [box,column,height,div,ite_eq_right (show ¬i%172 < 2 by omega),
    ite_eq_right (show ¬i%172 < 28 by omega),ite_eq_right (show ¬i%172 < 94 by omega)]

theorem first_three {k i : Nat} (hk : k ∈ [1,2,3]) (h : window k i) : live i = early := by
  have all : ([1,2,3].all fun n => (List.range' (172*n+94) 78).all fun t =>
      decide (live t = early)) = true := by decide +kernel
  unfold window at h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all k hk) i
    (List.mem_range'.mpr ⟨i-(172*k+94),by omega,by omega⟩))

end AtlasFrontier.Ten
