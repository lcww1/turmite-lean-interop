import SwitchGuard.Narrow

namespace AtlasFrontier.SwitchGuard.Coda
open TurmiteInterop

/-- Exclude the entire southeast quadrant, including the old mark. -/
def clear (z : Cell) := decide (z.1 < 376 ∨ 341 < z.2)

end AtlasFrontier.SwitchGuard.Coda
