import Five.Entrance

/-! Times are offsets from 905365. The first interval of failure
precedes every success. All other intervals are interruptions. -/
namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def firstPass : Nat → Nat
  | 1 | 2 | 3 | 6 | 7 => 100
  | 4 => 732
  | 5 => 122
  | 8 => 3172
  | 9 => 3648
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => 6832
  | _ => 7420

def gaps : Nat → List (Nat × Nat)
  | 3 => [(1186,1218),(3016,3048)]
  | 4 => [(2406,3172)]
  | 5 => [(1796,3172)]
  | 6 => [(1186,3172),(6066,6200),(6204,6222),(6258,6352),(6400,6662),(6666,6696)]
  | 7 => [(576,3172),(5456,6832)]
  | 8 => [(3350,3612),(3616,3648),(4846,6832)]
  | 9 => [(4236,6832)]
  | 18 => [(7286,7308)]
  | _ => []

def row (n : Nat) : Diagonal.Band :=
  ⟨n, if n = 19 then 0 else n, (0, firstPass n) :: gaps n⟩

def valid (n : Nat) : Bool := (row n).check axis marks plan 610 100 13

theorem verified : ((List.range 19).all fun j => valid (j+1)) = true := by
  decide +kernel

end AtlasFrontier.Five
