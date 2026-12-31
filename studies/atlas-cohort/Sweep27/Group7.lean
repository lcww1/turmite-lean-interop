import Sweep27.Table
import Sweep27.Block26110849

namespace AtlasFrontier.SwitchGuard.Losses
open Events TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem test26110196 : r26110196.test thin word ToPair.at26109952 243 = true :=
  by decide +kernel

theorem test26110260 : r26110260.test thin word ToPair.at26109952 307 = true :=
  by decide +kernel

theorem test26110580 : r26110580.test thin word ToPair.at26109952 627 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Losses
