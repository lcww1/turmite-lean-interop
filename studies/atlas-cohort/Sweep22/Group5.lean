import Sweep22.Test
import Switch16.Block17268736
import Switch16.Block17276019

namespace AtlasFrontier.SwitchGuard.Sweep
open Coda TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem probe17266040 : Sweep22.test thin word false false (-384,-164) at17265664 376 = true :=
  by decide +kernel

theorem probe17267416 : Sweep22.test thin word false false (-364,-368) at17266688 728 = true :=
  by decide +kernel

theorem probe17271817 : Sweep22.test thin word true false (367,-368) at17271808 9 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Sweep
