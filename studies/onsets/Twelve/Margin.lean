module

public import Twelve.Walk
public import Twelve.Delay

@[expose] public section


/-! A second rectangle at move 223, with one extra row and one extra
column. This trades size for the ability to change the start freely. -/
namespace AtlasFrontier.Verified.LLLLLRRLLRLL
open TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
namespace Margin

def band : Zone := {At223.band with frame := ⟨2,-1,5,8⟩, mask := 0xffffffffff}
def first : Packed := {At223.first with code := 0x1010100000107060000010702000001050200000004000000000108}
def last : Packed := {At223.last with code := 0x101010100010706020001070e090001050e060000040c0600000108030000010208}

theorem entry : band.Entry first (orbit band.word 223) :=
  Window.replay_entry (b := band) (a := first) seg223
    (by decide +kernel) (by decide +kernel)

theorem certificate : Rectangle band.word 223 74 band.drift band.frame :=
  Rectangle.of_checked (z := last) entry (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Margin

theorem all_rectangles (T : Nat) (ht : 223 ≤ T) :
    ∃ W, Rectangle band.word T 74 (1,1) W ∧ W.width = 5 ∧ W.height = 8 := by
  have margin : Rectangle band.word 223 74 (1,1) ⟨2,-1,5,8⟩ := Margin.certificate
  have tight : Rectangle band.word 223 74 (1,1) ⟨2,-1,4,7⟩ := At223.certificate
  refine margin.all_later ?_ T ht
  intro i hi
  have inside := tight.inside i hi
  simp only [Panel.Inside,shift] at inside ⊢
  omega

end AtlasFrontier.Verified.LLLLLRRLLRLL
