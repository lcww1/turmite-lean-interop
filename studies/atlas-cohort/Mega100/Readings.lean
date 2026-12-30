import Mega56Handoff
import LastFailure.Discrepancy

/-! Check finite queries in the old terminal segment, independently of the
long bridge. All offsets in `cut` are relative to 102,375,424. -/

namespace AtlasFrontier.Mega100.Times
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open Mega56Handoff (cut grid)
open TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem markers :
    (cut 217 (by decide)).cell ≠ shift (-2,-2) 1 (cut 9 (by decide)).cell ∧
    (cut 218 (by decide)).cell = shift (-2,-2) 1 (cut 10 (by decide)).cell ∧
    (cut 218 (by decide)).heading ≠ (cut 10 (by decide)).heading ∧
    read grid (cut 11 (by decide)).board (-301,-185) = 10 ∧
    read grid (cut 219 (by decide)).board (-303,-187) = 9 ∧
    (cut 138 (by decide)).cell = (-301,-189) ∧
    (cut 254 (by decide)).cell = (-301,-191) ∧
    (cut 218 (by decide)).cell = (-303,-185) ∧
    (cut 423 (by decide)).cell = (-304,-185) ∧
    (cut 255 (by decide)).cell = (-302,-191) ∧
    (cut 255 (by decide)).heading = .west := by decide +kernel

/-- An entirely filled mask, separate from the earlier irregular entrance. -/
def wide : Zone := ⟨⟨-308,-194,7,10⟩,2^70-1,band.word,(-2,-2)⟩

def beginCycle : Packed :=
  ⟨(-302,-191),.west,0xa0904020100000c0a06040100000c0908050100000f0a08050100000f0e0803010000090c090301000004050504010000010101010100000000000000000000000000000000⟩

def endCycle : Packed :=
  ⟨(-304,-193),.west,0xa0906040100000c0a09070201000c090a090402010f0b0c0a06040110100c090805010b100f0a080501060b0f0e0803010306090c0903010103040505040100010101010101⟩

/-- The southwest region intersects the storage frame on only 16 columns. -/
def inspected : Panel := ⟨-317,-275,16,91⟩

theorem checked : (inspected.cells.all fun z =>
    decide (read grid (cut 255 (by decide)).board z = (wide.expand beginCycle).symbols z)) = true :=
  by decide +kernel

end AtlasFrontier.Mega100.Times
