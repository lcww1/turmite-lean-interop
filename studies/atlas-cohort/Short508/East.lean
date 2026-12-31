import Short508.Profile

/-! Exact visited cells beyond the preperiod and the geometric location
of every nonzero phase choice on this part of the blank itinerary. -/
namespace AtlasFrontier.Short508.Choices
open TurmiteInterop TurmiteInterop.Itinerary
open Alphabet Sections LLLLLRLLLLRLLLLL
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def strip (k : Cell) := 0 ≤ k.1 ∧ k.1 < 6 ∧ -50 ≤ k.2 ∧ k.1+k.2 ≤ -28 ∧
    (k.1+k.2 = -28 → k.1 % 2 = 0)
instance (k : Cell) : Decidable (strip k) := by unfold strip; infer_instance

def sectionKeys := ((List.range 6).flatMap fun (x : Nat) =>
  (List.range 23).map fun (y : Nat) => ((x:Int),(y:Int)-50)).filter fun k => decide (strip k)

theorem shape {k : Cell} : k ∈ sectionKeys ↔ strip k := by
  simp only [sectionKeys,List.mem_filter,List.mem_flatMap,List.mem_map,List.mem_range,
    decide_eq_true_eq,and_iff_right_iff_imp]
  intro h
  unfold strip at h
  refine ⟨k.1.toNat,by omega,(k.2+50).toNat,by omega,?_⟩
  apply Prod.ext <;> simp only <;> omega

theorem size : sectionKeys.length = 120 ∧ sectionKeys.Nodup := by decide +kernel

private theorem right : (sectionKeys.all fun z => decide (z ∈ keys)) = true := by decide +kernel
private theorem left : (keys.all fun z => decide (strip z)) = true := by decide +kernel

theorem key_iff {k : Cell} : k ∈ plan.keys ↔ strip k := by
  rw [keys_eq]
  exact ⟨fun m => of_decide_eq_true (List.all_eq_true.mp left _ m),
    fun h => of_decide_eq_true (List.all_eq_true.mp right _ (shape.mpr h))⟩

def region (z : Cell) := -50 + z.1 % 6 ≤ z.1+z.2 ∧ z.1+z.2 ≤ -28 ∧
    (z.1+z.2 = -28 → z.1 % 2 = 0)

theorem strip_iff (z : Cell) : driftKey (6,-6) z ∈ plan.keys ↔ region z := by
  rw [key_iff]
  simp only [strip,region,driftKey,copyIndex,show ¬ ((6:Int) = 0) by decide,ite_false]
  omega

private theorem index {z : Cell} (east : 54 ≤ z.1) :
    ∃ i, site plan 9 i (driftKey plan.v z) = z := by
  refine ⟨(z.1/6-9).toNat,rebuild ?_⟩
  change copyIndex (6,-6) z = _
  simp only [copyIndex,show ¬ ((6:Int) = 0) by decide,ite_false]
  omega

/-- The upper diagonal contains only even columns. The lower limit
rises by one at each residue as x mod 6 increases. -/
theorem visited (z : Cell) (east : 54 ≤ z.1) :
    (∃ t, X t = z) ↔ region z := by
  rw [← strip_iff]
  constructor
  · rintro ⟨t,rfl⟩
    have late : 398006 ≤ t := by
      apply Nat.le_of_not_lt
      intro pre
      have b := seg398006.bounded t pre
      rw [Replay.Frame.start] at b
      have upper : (X t).1 < 34 := b.2.1
      omega
    exact (plan.mem_keys (K:=t) late).mpr ⟨t,Nat.le_refl _,Nat.lt_add_of_pos_right plan.positive,rfl⟩
  intro key
  obtain ⟨i,e⟩ := index east
  obtain ⟨t,_,here,_⟩ := ready.reached key i
  exact ⟨t,here.trans e⟩

theorem boundary (z : Cell) (inside : region z) :
    driftKey (6,-6) z ∈ active ↔ z.1+z.2 = -50 ∨ z.1+z.2 = -28 := by
  unfold region at inside
  simp only [active,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,driftKey,
    copyIndex,show ¬ ((6:Int) = 0) by decide,ite_false]
  omega

/-- At reached cells in these columns the two outer diagonals are
precisely where fitting a nonzero phase is possible. -/
theorem options (z : Cell) (east : 54 ≤ z.1) (hit : ∃ t, X t = z) (a : Nat) :
    Fits w blank z a ↔ a = 0 ∨
      (z.1+z.2 = -50 ∨ z.1+z.2 = -28) ∧ 11 ≤ a ∧ a < 16 := by
  have inside := (visited z east).mp hit
  obtain ⟨i,e⟩ := index east
  have choice := exact_phase ((strip_iff z).mpr inside) i a
  change site plan 9 i (driftKey (6,-6) z) = z at e
  rw [e] at choice
  rw [choice,allows]
  have := boundary z inside
  split <;> grind [permitted]

end AtlasFrontier.Short508.Choices
