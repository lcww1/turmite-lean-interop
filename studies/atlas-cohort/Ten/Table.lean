import Ten.Geometry

/-! Times are offsets from 9620165. The first interval of failure
precedes every success. All other intervals are interruptions. -/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def firstPass : Nat → Nat
  | 1 | 2 | 4 => 0
  | 3 => 172
  | 5 | 6 | 7 | 8 | 13 | 14 => 688
  | 9 => 1204
  | 10 => 1032
  | 11 => 862
  | 12 => 690
  | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => 2754
  | _ => 3096

def gaps : Nat → List (Nat × Nat)
  | 2 => [(94,172),(266,344),(438,516),(610,688)]
  | 3 => [(266,688)]
  | 4 => [(28,688)]
  | 5 => [(954,1032),(1814,1892),(2674,2752)]
  | 6 => [(1470,1720),(2502,2752)]
  | 7 => [(1060,1548),(2264,2752)]
  | 8 => [(716,1376),(2092,2752)]
  | 9 => [(1920,2752)]
  | 10 => [(1748,2752)]
  | 11 => [(1576,2754)]
  | 12 => [(1404,2754)]
  | 13 => [(888,1034),(1126,1204),(1232,2754)]
  | 14 => [(716,2754)]
  | 24 => [(2846,2924),(3018,3096)]
  | _ => []

def row (n : Nat) : Diagonal.Band :=
  ⟨n, if n = 25 then 0 else n, (0, firstPass n) :: gaps n⟩

def valid (n : Nat) : Bool := (row n).check axis marks plan 172 0 18

theorem verified : ((List.range 25).all fun j => valid (j+1)) = true := by
  decide +kernel

end AtlasFrontier.Ten
