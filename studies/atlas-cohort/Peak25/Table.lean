import Peak25.Entrance
import TurmiteInterop.Interruptions

/-! The lag schedule for the proposed entrance. Times are offsets from T.
The last row represents every multiplier from 87 onwards. -/
namespace AtlasFrontier.LastFailure.Peak25
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
open TurmiteInterop.Interruptions
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def firstPass (m : Nat) :=
  if m ≤ 42 then 0 else if m ≤ 47 then 134 else if m ≤ 51 then 184
  else if m ≤ 86 then 368 else 7544

def gaps : Nat → List (Nat × Nat)
  | 42 => [(16,134)]
  | 51 => [(200,368)]
  | 62 => [(5402,5520),(5536,5704),(5770,5888),(5904,6022)]
  | 63 => [(5218,6022)]
  | 64 => [(5034,6022)]
  | 65 => [(4298,4416),(4432,4600),(4850,6022)]
  | 66 => [(4114,4600),(4666,6022)]
  | 67 => [(3930,6022),(6824,6992),(7008,7126),(7376,7544)]
  | 68 => [(3746,6022),(6640,7176),(7192,7544)]
  | 69 => [(3562,6072),(6088,6206),(6456,7544)]
  | 70 => [(3378,6206),(6272,7544)]
  | 71 => [(3194,7544)]
  | 72 => [(3010,7544)]
  | 73 => [(2826,7544)]
  | 74 => [(2642,7544)]
  | 75 => [(2458,7544)]
  | 76 => [(2274,7544)]
  | 77 => [(2090,7544)]
  | 78 => [(1906,7544)]
  | 79 => [(1722,7544)]
  | 80 => [(1538,7544)]
  | 81 => [(1354,7544)]
  | 82 => [(1170,7544)]
  | 83 => [(986,7544)]
  | 84 => [(802,7544)]
  | 85 => [(618,7544)]
  | 86 => [(434,7544)]
  | _ => []

def row (n : Nat) : Diagonal.Band :=
  if n ≤ 41 then ⟨1,41,[(0,0)]⟩
  else ⟨n, if n = 87 then 0 else n, (0, firstPass n) :: gaps n⟩

def valid (n : Nat) : Bool := (row n).check axis marks plan 184 0 41

/-- Split reductions to keep peak memory bounded. -/
theorem low : valid 1 = true := by decide +kernel

theorem part0 : (List.range' 0 41).all (fun j => valid (j+1)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have := List.mem_range'.mp hj
  have eq : row (j+1) = row 1 := by simp [row,show j+1 ≤ 41 by omega]
  rw [valid,eq]
  exact low

theorem part41 : (List.range' 41 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part44 : (List.range' 44 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part47 : (List.range' 47 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part50 : (List.range' 50 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part53 : (List.range' 53 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part56 : (List.range' 56 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part59 : (List.range' 59 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part62 : (List.range' 62 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part65 : (List.range' 65 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part68 : (List.range' 68 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part71 : (List.range' 71 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part74 : (List.range' 74 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part77 : (List.range' 77 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part80 : (List.range' 80 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part83 : (List.range' 83 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part86 : (List.range' 86 1).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem verified : ((List.range 87).all fun j => valid (j+1)) = true := by
  have partition : List.range 87 =
    List.range' 0 41 ++
    List.range' 41 3 ++
    List.range' 44 3 ++
    List.range' 47 3 ++
    List.range' 50 3 ++
    List.range' 53 3 ++
    List.range' 56 3 ++
    List.range' 59 3 ++
    List.range' 62 3 ++
    List.range' 65 3 ++
    List.range' 68 3 ++
    List.range' 71 3 ++
    List.range' 74 3 ++
    List.range' 77 3 ++
    List.range' 80 3 ++
    List.range' 83 3 ++
    List.range' 86 1 := by decide
  rw [partition]
  simp only [List.all_append,
    part0, part41, part44, part47, part50, part53, part56, part59, part62, part65, part68, part71, part74, part77, part80, part83, part86, Bool.and_true]

end AtlasFrontier.LastFailure.Peak25
