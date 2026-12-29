import Segmented.LR
import Segmented.LLLLLLRRLRL

/-! Negative tests on certificates, including a corrupted cell away from the head. -/
namespace AtlasFrontier.Verified
open TurmiteInterop TurmiteInterop.Replay
set_option autoImplicit false

namespace LLLLLLRRLRL

theorem reject_modified_checkpoint :
    grid.check (ant band) initial 64 {at64 with board := at64.board ^^^ 1} = false ∧
    grid.check (ant band) initial 64 {at64 with heading := .west} = false ∧
    grid.check (ant band) initial 63 at64 = false ∧
    grid.chain (ant band) initial [(64,at64),(64,at64)] = none := by decide +kernel

theorem complete_chain :
    grid.chain (ant band) initial [(64,at64),(64,at128),(49,at177)] = some (177,at177) :=
  by decide +kernel

end LLLLLLRRLRL

namespace LR

/-- Even on a one-cell board the departing head may land outside. A second
write there fails. Insufficient phase width must also fail immediately. -/
theorem reject_overflow :
    let f : Frame := ⟨0,0,1,1,1⟩
    f.run (ant band) 1 initial = some ⟨(-1,0),.west,1⟩ ∧
    f.run (ant band) 2 initial = none ∧
    ({f with bits := 0} : Frame).run (ant band) 1 initial = none := by decide +kernel

end LR
end AtlasFrontier.Verified
