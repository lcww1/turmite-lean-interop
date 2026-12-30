import GainFour.Logic
import GainFour.Variants
import GainOnly.Tape

/-! The 4,194,304-move checkpoint in three interchangeable frames. -/
namespace AtlasFrontier.GainFour
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
set_option Elab.async false

def widen : Continue.Padding := ⟨-120,-128,16,15,5,5,5,5,4⟩

theorem transported : widen.check at4194304 wide = true := by decide +kernel

theorem common : decode GainOnly.pad.target wide = decode grid at4194304 :=
  Continue.Padding.decode_eq transported

theorem reduced : decode grid at4194304 = decode tight compact :=
  Octa.Repack.decode_eq repacked

def extent : Replay.Frame := ⟨-105,-114,229,223,4⟩

theorem limits : Limits (decode grid at4194304) extent :=
  ⟨⟨-7,by decide +kernel⟩,⟨14,by decide +kernel⟩,
   ⟨28,by decide +kernel⟩,⟨-31,by decide +kernel⟩⟩

/-- Requiring whole tiles but allowing a shifted origin. -/
theorem minimum_tiled {f : Replay.Frame} {a : Snapshot}
    (eq : decode grid at4194304 = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    tight.width ≤ f.width ∧ tight.height ≤ f.height := by
  have bounds := limits.contained eq
  simp only [Octa.Repack.contains,extent] at bounds
  change 240 ≤ f.width ∧ 224 ≤ f.height
  omega

/-- Preserving the starting grid and adding whole rows or columns. -/
theorem minimum_padding {p : Continue.Padding} {a : Snapshot}
    (old : p.source = grid0) (eq : decode grid at4194304 = decode p.target a) :
    2 ≤ p.left ∧ 2 ≤ p.right ∧ 2 ≤ p.below ∧ 1 ≤ p.above := by
  have bounds := limits.contained eq
  change p.source = (⟨-88,-96,192,192,4⟩ : Replay.Frame) at old
  simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at old
  simp only [Octa.Repack.contains,extent,Continue.Padding.target,
    Continue.Padding.width,Continue.Padding.height] at bounds
  omega

theorem final_pose : at4194304.cell = (32,84) ∧ at4194304.heading = .south := by
  decide +kernel
end AtlasFrontier.GainFour
