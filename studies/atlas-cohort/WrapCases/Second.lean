import WrapLong.LRRRRLRRRLLRRR
import WrapCases.LRRRRLRRRLLRRR
import WrapCases.Crossing

namespace AtlasFrontier.WrapCases.LRRRRLRRRLLRRR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Short62 Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem verified : Proved claim := proved WrapLong.LRRRRLRRRLLRRR.replay

def result : Record := recordAt WrapLong.LRRRRLRRRLLRRR.replay

theorem rectangle (s : Nat) : (∃ q v, Good band.word s q v) ↔ 3440876 ≤ s :=
  verified.any_rectangle s

theorem wrap : Crossing band.word 3440817 240 7 true := by
  have walk : Path band.word 3440817 240 path :=
    trace_sound (seg3440817 WrapLong.LRRRRLRRRLLRRR.replay) (by decide +kernel)
  exact crossing (by decide) (by decide) verified.events walk broad plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

end AtlasFrontier.WrapCases.LRRRRLRRRLLRRR
