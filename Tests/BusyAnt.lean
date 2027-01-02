module

public import TurmiteInterop.RayReset
public import TurmiteInterop.Winding

/-! Merlin's 104-step calculation in the canonical north-facing frame.
The realisation below uses 22 painted cells derived from tomarigi’s record 1. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Tests.BusyAnt
open Onset Itinerary

def cycle := "LLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLRLRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRR".toList

def advance (pose : Cell × Side) (r : Char) : Cell × Side :=
  let h := Parity.turn (if r = 'L' then .left else .right) pose.2
  (neighbour pose.1 h, h)

def trace (a : Cell × Side) : List Char → List (Cell × Side)
  | [] => [a]
  | r::rs => a :: trace (advance a r) rs

def path := trace ((0,0), .north) cycle
def sites := path.dropLast.map Prod.fst
def departures : List Nat := [7,18,25,26,27,28,29,32,33,34,35,36,37,38,39,55,60,63,64,65,69,70]

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem shape : cycle.length = 104 ∧ cycle.count 'R' = 58 ∧ cycle.count 'L' = 46 ∧
    path.getLast? = some ((2,-2),.north) ∧ checkLeast sites (2,-2) 104 = true := by
  decide +kernel

theorem primitive : ((List.range 103).all fun i =>
    cycle.lex (cycle.rotateLeft (i+1)) (fun x y => decide (x < y))) = true := by
  decide +kernel

theorem last_list : lastIndices sites (2,-2) = departures := by decide +kernel

theorem entry_list : departures.map (fun j => (j+1)%104) =
    [8,19,26,27,28,29,30,33,34,35,36,37,38,39,40,56,61,64,65,66,70,71] := by
  decide +kernel

/-- Apply the classification to any realisation of this block in this frame. -/
theorem entries {s : State} (ok : Valid binary s) (paint : Painted s)
    (rep : Repeats binary s 0 104 (2,-2)) (path_eq : block binary s 0 104 = sites)
    {j : Nat} (hj : j < 104) (k : Nat) :
    (∃ r, Valid binary r ∧ Painted r ∧ Matches binary (walk binary s j) r k ∧
      ObservationStart binary r 104 (2,-2) (k+1)) ↔ j ∈ departures := by
  obtain ⟨tail,last⟩ := cut rep (Nat.zero_le j)
  rw [realizable_iff (valid_walk ok j) (painted_walk _ paint j) (by decide) tail,
    last,← last_list,← path_eq,lastIndices_iff rep.translates (by decide) (by decide) hj,Nat.zero_add]
  have lt : old binary s j < 2 := read_valid ok j
  exact ⟨And.left,fun h => ⟨h,1-old binary s j,show 1-old binary s j < 2 by omega,
    show 1-old binary s j ≠ old binary s j by omega⟩⟩

theorem signed : content 104 (-2,2) (-3) = 1 ∧ content 104 (0,-2) 3 = 1 ∧
    content 104 (2,2) 2 = 2 ∧ content 208 (4,-4) 6 = 2 := by decide +kernel

theorem controls : checkLeast [(0,0),(0,1),(1,1),(1,2)] (2,2) 4 = false ∧
    later (0,-2) ((1,2000),5) ((1,0),7) = true ∧
    later (0,-2) ((1,2001),5) ((1,0),7) = false ∧
    later (2,-2) ((2,-2),0) ((0,0),2) = false := by decide +kernel

def paint : List Cell :=
  [(-5,1),(-5,2),(-4,-2),(-4,-1),(-4,0),(-4,3),(-3,-1),(-3,1),(-3,2),(-3,3),
   (-2,-1),(-2,2),(-1,-2),(-1,-1),(-1,0),(-1,2),(0,-2),(0,-1),(0,0),(0,2),(1,-1),(1,0)]

def start : State := ⟨(0,0),.north,fun c => if c ∈ paint then 1 else 0⟩

theorem valid : Valid binary start := by
  intro z
  change (if z ∈ paint then 1 else 0) < 2
  split <;> decide

theorem support : ∀ z, z ∉ paint → start.symbols z = 0 := by
  intro z hz
  exact ite_eq_right hz

theorem trajectory : block binary start 0 104 = sites := by decide +kernel

theorem itinerary : ((List.range 104).map fun i =>
    if old binary start i = 0 then 'R' else 'L') = cycle := by decide +kernel

theorem reset : checkReset binary start 104 (2,-2) paint sites = true := by decide +kernel

theorem highway : Repeats binary start 0 104 (2,-2) :=
  checkReset_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    support trajectory reset

theorem least : LeastLag (PosPeriod binary start) 104 :=
  least_of_winding valid (by decide) (v := (2,-2)) (N := 0) (by decide)
    (fun i hi => ⟨(highway i hi).1,(highway i hi).2.1⟩) (by decide +kernel)

theorem classification {j : Nat} (hj : j < 104) (k : Nat) :
    (∃ r, Valid binary r ∧ Painted r ∧ Matches binary (walk binary start j) r k ∧
      ObservationStart binary r 104 (2,-2) (k+1)) ↔ j ∈ departures :=
  entries valid ⟨paint,support⟩ highway trajectory hj k

theorem realise {j : Nat} (hj : j < 104) (mem : j ∈ departures) (k : Nat) :
    ∃ r, Valid binary r ∧ Painted r ∧ Matches binary (walk binary start j) r k ∧
      PositionStart binary r 104 (2,-2) k ∧ PoseStart binary r 104 (2,-2) (k+1) ∧
      ObservationStart binary r 104 (2,-2) (k+1) := by
  obtain ⟨r,ok,finite,follow,entry⟩ := (classification hj k).mpr mem
  obtain ⟨a,b⟩ := binary_onsets ok entry
  exact ⟨r,ok,finite,follow,a,b,entry⟩

theorem zero_entry : ObservationStart binary start 104 (2,-2) 0 :=
  ⟨highway,fun B _ => Nat.zero_le B⟩

theorem revisited : ¬ Last binary start 0 := by
  have h := lastIndices_iff highway.translates (by decide) (by decide) (show 0 < 104 by decide)
  rw [trajectory,last_list] at h
  exact fun e => (by decide : 0 ∉ departures) (h.mpr e)

end TurmiteInterop.Tests.BusyAnt
