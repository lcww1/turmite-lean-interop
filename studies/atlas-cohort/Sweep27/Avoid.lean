import SwitchGuard.Narrow

namespace AtlasFrontier.SwitchGuard.Returns24
open TurmiteInterop

/-- Exclude two specific sites on all departures up to the late return. -/
def pair (z : Cell) := decide (z ≠ (446,395) ∧ z ≠ (-246,521))
def three (z : Cell) := pair z && decide (z ≠ (443,394))

end AtlasFrontier.SwitchGuard.Returns24
