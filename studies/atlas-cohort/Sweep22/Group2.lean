import Sweep22.Test
import Switch16.Block17268736

namespace AtlasFrontier.SwitchGuard.Sweep
open Coda TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem probe17260154 : Sweep22.test thin word true true (-11,463) at17259520 634 = true :=
  by decide +kernel

theorem probe17260310 : Sweep22.test thin word true true (-15,485) at17259520 790 = true :=
  by decide +kernel

theorem probe17260995 : Sweep22.test thin word false true (-152,485) at17260544 451 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Sweep
