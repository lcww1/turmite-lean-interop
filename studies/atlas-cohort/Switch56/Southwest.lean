import Switch56.Bands

namespace AtlasFrontier.SwitchGuard.Survey56
open TurmiteInterop TurmiteInterop.Itinerary.Corner FiftySix
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

private theorem sw0 : band southwest false false 0 12 = true := by decide +kernel
private theorem sw1 : band southwest false false 12 12 = true := by decide +kernel
private theorem sw2 : band southwest false false 24 12 = true := by decide +kernel
private theorem sw3 : band southwest false false 36 12 = true := by decide +kernel
private theorem sw4 : band southwest false false 48 12 = true := by decide +kernel
private theorem sw5 : band southwest false false 60 16 = true := by decide +kernel

theorem sw : southwest.verify false false thin at58720256 = true :=
  bands (by decide +kernel) sw0 sw1 sw2 sw3 sw4 sw5

end AtlasFrontier.SwitchGuard.Survey56
