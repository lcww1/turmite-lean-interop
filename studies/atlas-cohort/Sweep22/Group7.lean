import Sweep22.Test
import Switch16.Block17276019

namespace AtlasFrontier.SwitchGuard.Sweep
open Coda TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem probe17276017 : Sweep22.test thin word true false (375,332) at17275904 113 = true :=
  by decide +kernel

theorem probe17276105 : Sweep22.test thin word true false (377,342) at17276019 86 = true :=
  by decide +kernel

theorem probe17276157 : Sweep22.test thin word true false (379,348) at17276019 138 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Sweep
