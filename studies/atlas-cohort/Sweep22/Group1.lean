import Sweep22.Test
import Switch16.Block17268736

namespace AtlasFrontier.SwitchGuard.Sweep
open Coda TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem probe17257258 : Sweep22.test thin word true true (379,369) at17256448 810 = true :=
  by decide +kernel

theorem probe17258274 : Sweep22.test thin word true true (225,383) at17257472 802 = true :=
  by decide +kernel

theorem probe17258558 : Sweep22.test thin word true true (221,429) at17258496 62 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Sweep
