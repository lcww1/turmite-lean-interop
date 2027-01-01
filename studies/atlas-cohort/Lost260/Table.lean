import Lost260.Entrance
import TurmiteInterop.Interruptions

/-! The lag schedule for the proposed entrance. Times are offsets from T.
The last row represents every multiplier from 35 onwards. -/
namespace AtlasFrontier.LastFailure.Lost260
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
open TurmiteInterop.Interruptions
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def firstPass (m : Nat) :=
  if m ≤ 16 then 256 else if m = 17 then 965 else if m = 18 then 701
  else if m = 19 then 1487 else if m = 20 then 1223 else if m ≤ 27 then 7301
  else if m ≤ 29 then 7829 else if m = 30 then 8087 else if m ≤ 34 then 8351 else 8615

def gaps : Nat → List (Nat × Nat)
  | 13 => [(2011,2015),(5443,5447)]
  | 14 => [(1483,1751),(3595,3599),(5179,5447)]
  | 15 => [(955,1487),(3331,3599),(4915,5447)]
  | 16 => [(427,1229),(2803,2807),(3067,3605),(4387,4391),(4651,5453)]
  | 17 => [(2011,2015),(2539,3605),(4123,5453),(6499,6503)]
  | 18 => [(955,959),(1219,1223),(1483,1751),(2275,3605),(3859,5453),(6235,6503)]
  | 19 => [(2011,5453),(5971,6503),(7291,7295)]
  | 20 => [(1483,1487),(1747,5453),(5707,6503),(6763,6767),(7027,7301)]
  | 26 => [(7819,7823)]
  | 27 => [(7457,7823)]
  | 29 => [(8083,8087)]
  | 30 => [(8347,8351)]
  | 34 => [(8611,8615)]
  | _ => []

def row (n : Nat) : Diagonal.Band :=
  ⟨n, if n = 35 then 0 else n, (0, firstPass n) :: gaps n⟩

def valid (n : Nat) : Bool := (row n).check axis marks plan 264 256 33

theorem part0 : (List.range' 0 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part3 : (List.range' 3 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part6 : (List.range' 6 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part9 : (List.range' 9 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part12 : (List.range' 12 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part15 : (List.range' 15 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part18 : (List.range' 18 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part21 : (List.range' 21 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part24 : (List.range' 24 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part27 : (List.range' 27 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part30 : (List.range' 30 3).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part33 : (List.range' 33 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem verified : ((List.range 35).all fun j => valid (j+1)) = true := by
  have partition : List.range 35 =
    List.range' 0 3 ++
    List.range' 3 3 ++
    List.range' 6 3 ++
    List.range' 9 3 ++
    List.range' 12 3 ++
    List.range' 15 3 ++
    List.range' 18 3 ++
    List.range' 21 3 ++
    List.range' 24 3 ++
    List.range' 27 3 ++
    List.range' 30 3 ++
    List.range' 33 2 := by decide
  rw [partition]
  simp only [List.all_append,
    part0, part3, part6, part9, part12, part15, part18, part21, part24, part27, part30, part33, Bool.and_true]

end AtlasFrontier.LastFailure.Lost260
