import Switch40.Band0
import Switch40.Band1
import Switch40.Band2
import Switch40.Band3
import Switch40.Band4
import Switch40.Band5

namespace AtlasFrontier.SwitchGuard.Survey40
open TurmiteInterop TurmiteInterop.Itinerary.Corner Forty
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem se : southeast.verify true false thin at41943040 = true :=
  bands (by decide +kernel) b0 b1 b2 b3 b4 b5

end AtlasFrontier.SwitchGuard.Survey40
