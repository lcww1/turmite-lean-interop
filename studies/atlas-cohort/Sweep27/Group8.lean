import Sweep27.Table
import Sweep27.Block26110849
import Sweep27.Block27241345
import Sweep27.Block29136120

namespace AtlasFrontier.SwitchGuard.Losses
open Events TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem test26110581 : r26110581.test thin word ToPair.at26109952 628 = true :=
  by decide +kernel

theorem test27235247 : r27235247.test thin word AfterThree.at27235201 45 = true :=
  by decide +kernel

theorem test29136052 : r29136052.test thin word EndSweep.at29136043 8 = true :=
  by decide +kernel

end AtlasFrontier.SwitchGuard.Losses
