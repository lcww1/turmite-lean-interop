import GainOnly.LLRRLLR
import GainOnly.Padded
import GainOnly.Boundary
import GainOnly.Onsets

/-! The blank prefix and the final 147 moves are proved independently.
The middle of the walk remains an explicit hypothesis. -/
namespace AtlasFrontier.GainOnly
open LastFailure.LLRRLLR
set_option autoImplicit false

theorem arrival (rest : Bridge) : Arrival 80669075 :=
  from_late (from_prefix LLRRLLR.replay rest)

/-- All four onset times and the all-lag classification conditional on the bridge. -/
theorem verified (rest : Bridge) : Short62.Proved claim :=
  clocks (from_prefix LLRRLLR.replay rest)

end AtlasFrontier.GainOnly
