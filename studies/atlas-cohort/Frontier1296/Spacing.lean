import Quad.LLRRRRLRRLRLRLRR

/-! Use the very same segment theorem that each benchmark compiles. -/
namespace AtlasFrontier.Short.Through1296.Spacing
open TurmiteInterop TurmiteInterop.SparseReplay
open AtlasFrontier.Quad.LLRRRRLRRLRLRLRR
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
set_option autoImplicit false
set_option maxRecDepth 65536

theorem opening : Segment AtlasFrontier.Quad.LLRRRRLRRLRLRLRR.grid (ant band) initial at245760 245760 :=
  lifted.append ((block196608.append block204800).append
    ((block212992.append block221184).append
      (block229376.append (block237568.append block245760))))

/-- Any proof of this segment extends precisely the same blank trajectory.
The premise includes the complete start and finish snapshots. -/
theorem complete (tail : Segment AtlasFrontier.Quad.LLRRRRLRRLRLRLRR.grid (ant band) at245760 at262144 16384) :
    Segment AtlasFrontier.Quad.LLRRRRLRRLRLRLRR.grid (ant band) initial at262144 262144 :=
  opening.append tail

end AtlasFrontier.Short.Through1296.Spacing
