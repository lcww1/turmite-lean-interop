import GainSixteen.OneCell

/-! Keep the existing entrance layout but store each digit in three bits.
One additional phase, read from a seventh tile, decides the earlier
boundary. No new comparison over an entire checkpoint is necessary. -/
namespace AtlasFrontier.GainSixteen
open TurmiteInterop TurmiteInterop.SparseReplay
open LastFailure.LLRRLLR
open GainOnly (Test screen accepts)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

abbrev destination := screen.frame 3

/-- Keep the low three bits of each four-bit digit. The layout theorem
checks every target after conversion. -/
def compress (n : Nat) : Nat :=
  (List.range 256).foldl (fun r j => r ||| (((n >>> (4*j)) % 8) <<< (3*j))) 0

def tests : List Test := GainOnly.tests.map fun m => ⟨m.key,compress m.mask,compress m.expected⟩

theorem layout : GainOnly.complete screen 3 band start tests = true := by decide +kernel

theorem keys : tests.map Test.key = [469,494,495,520,521,546] ∧
    tile destination extra = 470 ∧ slot destination extra = 224 := by decide +kernel

def passes (s : Snapshot) : Bool :=
  let v := read destination s.board extra
  decide (v = 0 ∨ v = 3 ∨ v = 4)

def acceptsAll (s : Snapshot) : Bool := accepts start tests s && passes s

/-- A checker test, with no assertion that these artificial tapes occur
on the blank walk. Changing just the extra digit preserves the six masks. -/
def sample (v : Nat) : Snapshot :=
  let base := tests.foldl (fun b m => b.write m.key m.expected) Board.empty
  ⟨start.cell,PowerTransfer.side start.face,put destination base extra v⟩

theorem distinguishes :
    accepts start tests (sample 1) = true ∧ acceptsAll (sample 1) = false ∧
    accepts start tests (sample 4) = true ∧ acceptsAll (sample 4) = true := by decide +kernel

end AtlasFrontier.GainSixteen
