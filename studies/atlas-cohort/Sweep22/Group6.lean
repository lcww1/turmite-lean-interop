import Sweep22.Test
import Switch16.Block17276019

namespace AtlasFrontier.SwitchGuard.Sweep
open Coda TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem probe17275921 : Sweep22.test thin word true false (369,318) at17275904 17 = true :=
  by decide +kernel

theorem probe17275937 : Sweep22.test thin word true false (371,320) at17275904 33 = true :=
  by decide +kernel

theorem probe17275953 : Sweep22.test thin word true false (373,322) at17275904 49 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Sweep
