import Frontier24504.Comparisons
import Frontier6668.Frequency

namespace AtlasFrontier.Short.Through24504
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

namespace Split
open TurmiteLean.Highways.Frontier.LLLLRLLLRRLRLLRR
open Through876 (lineKey lineBlock)

def keys := (departures band period a0).reverse.map (driftKey band.drift)
def singletons : List Cell := [(0,-292),(2,-294),(4,-296),(6,-298),(8,-300),(10,-302)]

def populations (s : Int) : List Nat :=
  (List.range 12).map fun (i : Nat) => keys.count ((i:Int),s-i)

def lineVisits (s : Int) :=
  (lineBlock lineLLLLRLLLRRLRLLRR.row).count (lineKey band.drift (0,s))

def selectedLine (s : Int) := keys.filter (fun z => decide (z.1 + z.2 = s))
theorem line_profile (s : Int) :
    populations s = (List.range 12).map (fun (i : Nat) => (selectedLine s).count ((i:Int),s-i)) := by
  apply List.map_congr_left
  intro i _
  symm
  apply List.count_filter
  simp
  omega

/-- The singleton line has 30 visits. The minimizing line has 24 visits,
all in classes visited four times. A zero denotes an absent class. -/
theorem two_lines :
    lineVisits (-292) = 30 ∧ populations (-292) = [1,4,1,4,1,4,1,4,1,4,1,4] ∧
    lineVisits (-462) = 24 ∧ populations (-462) = [4,0,4,0,4,0,4,0,4,0,4,0] := by
  rw [line_profile, line_profile]
  decide +kernel

end Split
end AtlasFrontier.Short.Through24504
