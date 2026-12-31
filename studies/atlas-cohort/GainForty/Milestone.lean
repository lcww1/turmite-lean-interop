import GainForty.Shared
import Repack

/-! Count nonzero phases in the milestone snapshot by strips one tile
high. A wrapped phase of zero is not counted, even on a visited site. -/
namespace AtlasFrontier.GainForty
open LLRRLLR
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

private theorem band0 : Repack.countRows grid1 at41943040 0 16 = 57 := by decide +kernel
private theorem band1 : Repack.countRows grid1 at41943040 16 16 = 1472 := by decide +kernel
private theorem band2 : Repack.countRows grid1 at41943040 32 16 = 3048 := by decide +kernel
private theorem band3 : Repack.countRows grid1 at41943040 48 16 = 3435 := by decide +kernel
private theorem band4 : Repack.countRows grid1 at41943040 64 16 = 3771 := by decide +kernel
private theorem band5 : Repack.countRows grid1 at41943040 80 16 = 3917 := by decide +kernel
private theorem band6 : Repack.countRows grid1 at41943040 96 16 = 4034 := by decide +kernel
private theorem band7 : Repack.countRows grid1 at41943040 112 16 = 4308 := by decide +kernel
private theorem band8 : Repack.countRows grid1 at41943040 128 16 = 4297 := by decide +kernel
private theorem band9 : Repack.countRows grid1 at41943040 144 16 = 4456 := by decide +kernel
private theorem band10 : Repack.countRows grid1 at41943040 160 16 = 4490 := by decide +kernel
private theorem band11 : Repack.countRows grid1 at41943040 176 16 = 4551 := by decide +kernel
private theorem band12 : Repack.countRows grid1 at41943040 192 16 = 4635 := by decide +kernel
private theorem band13 : Repack.countRows grid1 at41943040 208 16 = 4528 := by decide +kernel
private theorem band14 : Repack.countRows grid1 at41943040 224 16 = 4580 := by decide +kernel
private theorem band15 : Repack.countRows grid1 at41943040 240 16 = 4489 := by decide +kernel
private theorem band16 : Repack.countRows grid1 at41943040 256 16 = 4530 := by decide +kernel
private theorem band17 : Repack.countRows grid1 at41943040 272 16 = 4450 := by decide +kernel
private theorem band18 : Repack.countRows grid1 at41943040 288 16 = 4221 := by decide +kernel
private theorem band19 : Repack.countRows grid1 at41943040 304 16 = 3995 := by decide +kernel
private theorem band20 : Repack.countRows grid1 at41943040 320 16 = 3766 := by decide +kernel
private theorem band21 : Repack.countRows grid1 at41943040 336 16 = 3270 := by decide +kernel
private theorem band22 : Repack.countRows grid1 at41943040 352 16 = 1033 := by decide +kernel

attribute [local irreducible] Repack.countRows

theorem forty_population : Repack.countRows grid1 at41943040 0 grid1.height = 85333 := by
  have h0 := band0
  have h1 := Repack.joinCount h0 band1
  have h2 := Repack.joinCount h1 band2
  have h3 := Repack.joinCount h2 band3
  have h4 := Repack.joinCount h3 band4
  have h5 := Repack.joinCount h4 band5
  have h6 := Repack.joinCount h5 band6
  have h7 := Repack.joinCount h6 band7
  have h8 := Repack.joinCount h7 band8
  have h9 := Repack.joinCount h8 band9
  have h10 := Repack.joinCount h9 band10
  have h11 := Repack.joinCount h10 band11
  have h12 := Repack.joinCount h11 band12
  have h13 := Repack.joinCount h12 band13
  have h14 := Repack.joinCount h13 band14
  have h15 := Repack.joinCount h14 band15
  have h16 := Repack.joinCount h15 band16
  have h17 := Repack.joinCount h16 band17
  have h18 := Repack.joinCount h17 band18
  have h19 := Repack.joinCount h18 band19
  have h20 := Repack.joinCount h19 band20
  have h21 := Repack.joinCount h20 band21
  have h22 := Repack.joinCount h21 band22
  exact h22

end AtlasFrontier.GainForty
