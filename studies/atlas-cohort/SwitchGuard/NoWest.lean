import SwitchGuard.ApproachData

/-! A stricter departure check inside the late projection. This also
keeps the western neighbour of the corner untouched for 769,664 moves. -/
namespace AtlasFrontier.SwitchGuard.Approach
open TurmiteInterop
def avoid (z : Cell) := keep z && decide (z ≠ (542,302))
end AtlasFrontier.SwitchGuard.Approach
