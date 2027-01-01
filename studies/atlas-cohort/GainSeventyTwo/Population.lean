import GainSeventyTwo.Shared
import Repack

/-! Count nonzero phases in the endpoint snapshot, independently of
its northwest records or the number of distinct sites visited. -/
namespace AtlasFrontier.GainSeventyTwo
open LLRRLLR
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option Elab.async false

private theorem row0 : Repack.countRows grid at75497472 0 16 = 83 := by decide +kernel
private theorem row1 : Repack.countRows grid at75497472 16 16 = 1698 := by decide +kernel
private theorem row2 : Repack.countRows grid at75497472 32 16 = 3300 := by decide +kernel
private theorem row3 : Repack.countRows grid at75497472 48 16 = 3779 := by decide +kernel
private theorem row4 : Repack.countRows grid at75497472 64 16 = 4038 := by decide +kernel
private theorem row5 : Repack.countRows grid at75497472 80 16 = 4236 := by decide +kernel
private theorem row6 : Repack.countRows grid at75497472 96 16 = 4341 := by decide +kernel
private theorem row7 : Repack.countRows grid at75497472 112 16 = 4478 := by decide +kernel
private theorem row8 : Repack.countRows grid at75497472 128 16 = 4593 := by decide +kernel
private theorem row9 : Repack.countRows grid at75497472 144 16 = 4695 := by decide +kernel
private theorem row10 : Repack.countRows grid at75497472 160 16 = 4700 := by decide +kernel
private theorem row11 : Repack.countRows grid at75497472 176 16 = 4898 := by decide +kernel
private theorem row12 : Repack.countRows grid at75497472 192 16 = 4943 := by decide +kernel
private theorem row13 : Repack.countRows grid at75497472 208 16 = 5000 := by decide +kernel
private theorem row14 : Repack.countRows grid at75497472 224 16 = 5027 := by decide +kernel
private theorem row15 : Repack.countRows grid at75497472 240 16 = 5048 := by decide +kernel
private theorem row16 : Repack.countRows grid at75497472 256 16 = 4945 := by decide +kernel
private theorem row17 : Repack.countRows grid at75497472 272 16 = 4911 := by decide +kernel
private theorem row18 : Repack.countRows grid at75497472 288 16 = 4889 := by decide +kernel
private theorem row19 : Repack.countRows grid at75497472 304 16 = 4728 := by decide +kernel
private theorem row20 : Repack.countRows grid at75497472 320 16 = 4476 := by decide +kernel
private theorem row21 : Repack.countRows grid at75497472 336 16 = 4241 := by decide +kernel
private theorem row22 : Repack.countRows grid at75497472 352 16 = 4053 := by decide +kernel
private theorem row23 : Repack.countRows grid at75497472 368 16 = 3565 := by decide +kernel
private theorem row24 : Repack.countRows grid at75497472 384 16 = 1350 := by decide +kernel

theorem population : Repack.countRows grid at75497472 0 grid.height = 102015 := by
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
  have h24 := Repack.joinCount h23 row24
  exact h24

end AtlasFrontier.GainSeventyTwo
