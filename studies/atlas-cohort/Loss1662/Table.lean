import TwoWait.Entrance
import TurmiteInterop.Interruptions

/-! The lag schedule for the proposed entrance. Times are offsets from T.
The last row represents every multiplier from 28 onwards. -/
namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
open TurmiteInterop.Interruptions
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def firstPass (m : Nat) :=
  if m ≤ 3 then 1270 else if m = 4 then 1530 else if m ≤ 11 then 1788
  else if m = 12 then 2830 else if m = 13 then 3090 else if m = 14 then 2570
  else if m = 22 then 12968 else if m ≤ 26 then 12710 else if m = 27 then 15568 else 18688

def gaps : Nat → List (Nat × Nat)
  | 3 => [(1420,1528)]
  | 4 => [(1680,1788)]
  | 10 => [(2980,3088),(3500,3608),(5580,5688),(6100,6208),(8700,8808),(11300,11408)]
  | 11 => [(2450,2830),(2980,3088),(3760,3868),(5310,5690),(5840,5948),(6620,6728),(8170,8550),(9480,9588),(11030,11410)]
  | 12 => [(2980,3350),(3500,3608),(4280,4388),(4530,5950),(6100,6470),(6620,6728),(7400,7508),(7650,8290),(9220,9590),(9740,9848),(10520,10628),(10770,11410)]
  | 13 => [(3500,4650),(4800,6470),(6880,8030),(8180,8288),(8440,8548),(8960,9850),(10260,11410),(11560,11668),(11820,11928),(12340,12448)]
  | 14 => [(2720,6210),(6360,8288),(8430,9850),(10000,11928),(12070,12450),(12600,12708)]
  | 18 => [(14940,15048)]
  | 19 => [(14670,15050)]
  | 20 => [(14410,15050),(15200,15308)]
  | 21 => [(12860,12968),(13120,13228),(14150,15310),(15460,15568),(18320,18428),(18580,18688)]
  | 22 => [(13890,15568),(18060,18688)]
  | 23 => [(13630,15568),(17790,18688)]
  | 24 => [(13370,15568),(17530,18688)]
  | 25 => [(13110,15568),(17020,17128),(17270,18688)]
  | 26 => [(12850,15568),(16240,16348),(16500,16608),(16760,18688)]
  | 27 => [(15720,15828),(15970,18688)]
  | _ => []

def row (n : Nat) : Diagonal.Band :=
  ⟨n, if n = 28 then 0 else n, (0, firstPass n) :: gaps n⟩

def valid (n : Nat) : Bool := (row n).check axis marks plan 260 1270 72

theorem part0 : (List.range' 0 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part2 : (List.range' 2 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part4 : (List.range' 4 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part6 : (List.range' 6 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part8 : (List.range' 8 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part10 : (List.range' 10 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part12 : (List.range' 12 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part14 : (List.range' 14 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part16 : (List.range' 16 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part18 : (List.range' 18 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part20 : (List.range' 20 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part22 : (List.range' 22 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part24 : (List.range' 24 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem part26 : (List.range' 26 2).all (fun j => valid (j+1)) = true := by
  decide +kernel

theorem verified : ((List.range 28).all fun j => valid (j+1)) = true := by
  have partition : List.range 28 =
    List.range' 0 2 ++
    List.range' 2 2 ++
    List.range' 4 2 ++
    List.range' 6 2 ++
    List.range' 8 2 ++
    List.range' 10 2 ++
    List.range' 12 2 ++
    List.range' 14 2 ++
    List.range' 16 2 ++
    List.range' 18 2 ++
    List.range' 20 2 ++
    List.range' 22 2 ++
    List.range' 24 2 ++
    List.range' 26 2 := by decide
  rw [partition]
  simp only [List.all_append,
    part0, part2, part4, part6, part8, part10, part12, part14, part16, part18, part20, part22, part24, part26, Bool.and_true]

end AtlasFrontier.LastFailure.Loss1662
