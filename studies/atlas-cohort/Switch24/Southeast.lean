import Switch24.Bands

namespace AtlasFrontier.SwitchGuard.Survey24
open TurmiteInterop TurmiteInterop.Itinerary.Corner TwentyFour
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

private theorem b0 : band southeast true false 0 12 = true :=
  by decide +kernel
private theorem b1 : band southeast true false 12 12 = true :=
  by decide +kernel
private theorem b2 : band southeast true false 24 12 = true :=
  by decide +kernel
private theorem b3 : band southeast true false 36 12 = true :=
  by decide +kernel
private theorem b4 : band southeast true false 48 12 = true :=
  by decide +kernel
private theorem b5 : band southeast true false 60 16 = true :=
  by decide +kernel

theorem se : southeast.verify true false thin at25165824 = true :=
  bands (by decide +kernel) b0 b1 b2 b3 b4 b5

end AtlasFrontier.SwitchGuard.Survey24
