import Sweep27.Table
import Sweep27.Block29136120

namespace AtlasFrontier.SwitchGuard.Losses
open Events TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem test29136088 : r29136088.test thin word EndSweep.at29136043 44 = true :=
  by decide +kernel

theorem test29136104 : r29136104.test thin word EndSweep.at29136043 60 = true :=
  by decide +kernel

theorem test29136120 : r29136120.test thin word EndSweep.at29136043 76 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Losses
