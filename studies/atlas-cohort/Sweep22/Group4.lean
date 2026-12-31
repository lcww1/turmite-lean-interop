import Sweep22.Test
import Switch16.Block17268736

namespace AtlasFrontier.SwitchGuard.Sweep
open Coda TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem probe17262555 : Sweep22.test thin word false true (-400,401) at17261568 987 = true :=
  by decide +kernel

theorem probe17264043 : Sweep22.test thin word false true (-402,151) at17263616 427 = true :=
  by decide +kernel

theorem probe17265352 : Sweep22.test thin word false false (-402,-58) at17265152 200 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Sweep
