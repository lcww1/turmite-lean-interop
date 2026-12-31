import GainFiftySix.Shared
import Repack

/-! Count nonzero phases in the endpoint snapshot, independently of
its northwest records or the number of distinct sites visited. -/
namespace AtlasFrontier.GainFiftySix
open LLRRLLR
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

private theorem row0 : Repack.countRows grid at58720256 0 16 = 724 := by decide +kernel
private theorem row1 : Repack.countRows grid at58720256 16 16 = 2848 := by decide +kernel
private theorem row2 : Repack.countRows grid at58720256 32 16 = 3535 := by decide +kernel
private theorem row3 : Repack.countRows grid at58720256 48 16 = 3787 := by decide +kernel
private theorem row4 : Repack.countRows grid at58720256 64 16 = 4092 := by decide +kernel
private theorem row5 : Repack.countRows grid at58720256 80 16 = 4164 := by decide +kernel
private theorem row6 : Repack.countRows grid at58720256 96 16 = 4329 := by decide +kernel
private theorem row7 : Repack.countRows grid at58720256 112 16 = 4447 := by decide +kernel
private theorem row8 : Repack.countRows grid at58720256 128 16 = 4603 := by decide +kernel
private theorem row9 : Repack.countRows grid at58720256 144 16 = 4571 := by decide +kernel
private theorem row10 : Repack.countRows grid at58720256 160 16 = 4727 := by decide +kernel
private theorem row11 : Repack.countRows grid at58720256 176 16 = 4807 := by decide +kernel
private theorem row12 : Repack.countRows grid at58720256 192 16 = 4848 := by decide +kernel
private theorem row13 : Repack.countRows grid at58720256 208 16 = 4826 := by decide +kernel
private theorem row14 : Repack.countRows grid at58720256 224 16 = 4909 := by decide +kernel
private theorem row15 : Repack.countRows grid at58720256 240 16 = 4595 := by decide +kernel
private theorem row16 : Repack.countRows grid at58720256 256 16 = 4681 := by decide +kernel
private theorem row17 : Repack.countRows grid at58720256 272 16 = 4741 := by decide +kernel
private theorem row18 : Repack.countRows grid at58720256 288 16 = 4493 := by decide +kernel
private theorem row19 : Repack.countRows grid at58720256 304 16 = 4273 := by decide +kernel
private theorem row20 : Repack.countRows grid at58720256 320 16 = 4134 := by decide +kernel
private theorem row21 : Repack.countRows grid at58720256 336 16 = 3788 := by decide +kernel
private theorem row22 : Repack.countRows grid at58720256 352 16 = 3102 := by decide +kernel
private theorem row23 : Repack.countRows grid at58720256 368 16 = 253 := by decide +kernel

theorem population : Repack.countRows grid at58720256 0 grid.height = 95277 := by
  have h0 := row0
  have h1 := Repack.joinCount h0 row1
  have h2 := Repack.joinCount h1 row2
  have h3 := Repack.joinCount h2 row3
  have h4 := Repack.joinCount h3 row4
  have h5 := Repack.joinCount h4 row5
  have h6 := Repack.joinCount h5 row6
  have h7 := Repack.joinCount h6 row7
  have h8 := Repack.joinCount h7 row8
  have h9 := Repack.joinCount h8 row9
  have h10 := Repack.joinCount h9 row10
  have h11 := Repack.joinCount h10 row11
  have h12 := Repack.joinCount h11 row12
  have h13 := Repack.joinCount h12 row13
  have h14 := Repack.joinCount h13 row14
  have h15 := Repack.joinCount h14 row15
  have h16 := Repack.joinCount h15 row16
  have h17 := Repack.joinCount h16 row17
  have h18 := Repack.joinCount h17 row18
  have h19 := Repack.joinCount h18 row19
  have h20 := Repack.joinCount h19 row20
  have h21 := Repack.joinCount h20 row21
  have h22 := Repack.joinCount h21 row22
  have h23 := Repack.joinCount h22 row23
  exact h23

end AtlasFrontier.GainFiftySix
