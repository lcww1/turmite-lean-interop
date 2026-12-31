import ShortMillion.Count

/-! The displacement (42,−42) preserves the diagonal number x+y
and the parity of x. The eighteen diagonals nearest the upper edge
have every residue modulo 42. Sixteen have only one permitted phase. -/
namespace AtlasFrontier.ShortMillion.Profile
open TurmiteInterop Short700.Packets
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def bandRows (lo hi : Int) := table.filter fun r =>
  decide (lo ≤ r.1.1 + r.1.2 ∧ r.1.1 + r.1.2 ≤ hi)

def bandStats (lo hi : Int) : Nat × Nat × Nat :=
  let rows := bandRows lo hi
  (rows.length,(rows.map Prod.snd).sum,rows.countP fun r => 1 < (phases r.2).length)

/-- Classes, departures and flexible classes in each band. -/
theorem bands :
    bandStats (-44) (-34) = (164,1355,88) ∧
    bandStats (-33) (-18) = (672,17242,0) ∧
    bandStats (-17) (-16) = (84,399,63) := by decide +kernel

private theorem length_by_band (lo hi : Int) :
    (alphabet word (bandRows lo hi)).length =
      ((bandRows lo hi).map fun r => (phases r.2).length).prod := by
  rw [Short700.Packets.length,size]
  apply congrArg List.prod
  apply List.map_congr_left
  intro r hr
  exact congrArg List.length (choices r (List.mem_filter.mp hr).1)

/-- The upper two diagonals contribute a factor of 105 for every
consecutive even-odd pair of columns in the section. -/
theorem factors :
    (alphabet word (bandRows (-44) (-34))).length = 9^25*7^16*6^20*5^12*4^8*3^7 ∧
    (alphabet word (bandRows (-33) (-18))).length = 1 ∧
    (alphabet word (bandRows (-17) (-16))).length = 105^21 ∧
    total = (9^25*7^16*6^20*5^12*4^8*3^7)*105^21 := by
  simp only [length_by_band]
  decide +kernel

/-- The rule for the complete diagonals −33 through −16. -/
def allowed (x q : Int) : List Nat :=
  if q = -16 then (if x % 2 = 0 then [0,1,2,14,15] else [0,1,2,3,4,14,15])
  else if q = -17 ∧ x % 2 ≠ 0 then [0,14,15]
  else [0]

private def upper := table.filter fun r => decide (-33 ≤ r.1.1 + r.1.2)

private theorem footprint :
    upper.map Prod.fst =
      (List.range 42).flatMap fun (x : Nat) => (List.range 18).map fun (j : Nat) =>
        ((x : Int),(j : Int)-33-x) := by decide +kernel

private theorem local_rule :
    (upper.all fun r => phases r.2 == allowed r.1.1 (r.1.1+r.1.2)) = true :=
  by decide +kernel

theorem filled (x q : Int) (hx : 0 ≤ x ∧ x < 42) (hq : -33 ≤ q ∧ q ≤ -16) :
    ∃ n, ((x,q-x),n) ∈ table ∧ phases n = allowed x q := by
  have mem : (x,q-x) ∈ upper.map Prod.fst := by
    rw [footprint]
    refine List.mem_flatMap.mpr ⟨x.toNat,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_map.mpr ⟨(q+33).toNat,List.mem_range.mpr (by omega),?_⟩
    exact Prod.ext (by simp; omega) (by simp; omega)
  obtain ⟨⟨k,n⟩,hk,e⟩ := List.mem_map.mp mem
  change k = (x,q-x) at e
  subst k
  have h := eq_of_beq (List.all_eq_true.mp local_rule _ hk)
  refine ⟨n,(List.mem_filter.mp hk).1,?_⟩
  change phases n = allowed x (x+(q-x)) at h
  rwa [show x+(q-x)=q by omega] at h

end AtlasFrontier.ShortMillion.Profile
