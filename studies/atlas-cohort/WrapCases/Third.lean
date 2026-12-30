import WrapCases.Gain
import WrapCases.Crossing

namespace AtlasFrontier.LastFailure.LLRRLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open AtlasFrontier.WrapCases
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem wrap {T : Nat} (hit : Arrival T) : Crossing band.word T 204 8 false := by
  have ht : 0 < T := by
    cases T with
    | zero =>
      change band.Entry start _ at hit
      have h : (0,0) = ((-170,95) : Cell) := hit.cell
      contradiction
    | succ _ => omega
  obtain ⟨walk,_,tr⟩ := evidence hit
  exact crossing ht (by decide) tr walk broad plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

end AtlasFrontier.LastFailure.LLRRLLR
