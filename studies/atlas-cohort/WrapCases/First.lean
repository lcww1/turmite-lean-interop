import WrapLong.LLRRLLLRLRR
import WrapCases.LLRRLLLRLRR
import WrapCases.Crossing

namespace AtlasFrontier.WrapCases.LLRRLLLRLRR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Short62 Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem verified : Proved claim := proved WrapLong.LLRRLLLRLRR.replay

def result : Record := recordAt WrapLong.LLRRLLLRLRR.replay

theorem rectangle (s : Nat) : (∃ q v, Good band.word s q v) ↔ 547533 ≤ s :=
  verified.any_rectangle s

theorem wrap : Crossing band.word 547533 62 3 true := by
  have walk : Path band.word 547533 62 path :=
    trace_sound (seg547533 WrapLong.LLRRLLLRLRR.replay) (by decide +kernel)
  exact crossing (by decide) (by decide) verified.events walk broad plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

end AtlasFrontier.WrapCases.LLRRLLLRLRR
