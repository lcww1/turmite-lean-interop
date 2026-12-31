import Sweep22.Test
import Switch16.Block17268736

namespace AtlasFrontier.SwitchGuard.Sweep
open Coda TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem probe17261687 : Sweep22.test thin word false true (-294,477) at17261568 119 = true :=
  by decide +kernel

theorem probe17262363 : Sweep22.test thin word false true (-388,429) at17261568 795 = true :=
  by decide +kernel

theorem probe17262443 : Sweep22.test thin word false true (-394,415) at17261568 875 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Sweep
