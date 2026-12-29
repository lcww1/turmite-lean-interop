import Frontier876.Coverage
import Frontier876.Residue
import Frontier876.Logs
import Frontier876.Example

/-! Census of the checked operations on the new blank prefixes. -/
namespace AtlasFrontier.Short.Through876
open TurmiteInterop TurmiteInterop.Itinerary
set_option maxRecDepth 65536
set_option maxHeartbeats 192000000
set_option Elab.async false

theorem aligned : logs.map Log.track = tracks := by rfl

def Log.changed (l : Log) := l.blocks.countP fun b => b.different > 0
def Log.full (l : Log) := l.blocks.countP fun b => b.different == 16
def Log.sites (l : Log) := (l.blocks.map Translation.sites).sum
def Log.disagreements (l : Log) := (l.blocks.map Translation.different).sum
def Log.within (l : Log) := l.blocks.countP fun b => b.earlier / 256 == b.later / 256
def Log.internal (l : Log) :=
  l.blocks.countP fun b => b.later % 256 != 0 && b.later % 256 + 16 < 256

theorem read_counts :
    logs.length = 45 ∧ (logs.map fun l => l.blocks.length).sum = 1568 ∧
    (logs.map Log.changed).sum = 973 ∧ (logs.map Log.full).sum = 106 ∧
    logs.countP (fun l => l.changed > 0) = 45 ∧ logs.countP (fun l => l.full > 0) = 19 ∧
    (logs.map Log.disagreements).sum = 6831 ∧ (logs.map Log.sites).sum = 15335 := by
  decide +kernel

theorem locations :
    (logs.map Log.within).sum = 103 ∧ (logs.map Log.internal).sum = 1390 := by
  decide +kernel

namespace Example
open TurmiteLean.Highways.Frontier.LLLLLLLLLLLLRLRR

/-- The same primitive word exhibits a residue effect on its prepared panel. -/
theorem line_split :
    let keys := (departures band period a0).reverse.map (driftKey band.drift)
    keys.count (0,268) = 12 ∧ keys.count (1,267) = 5 ∧
    (lineBlock lineLLLLLLLLLLLLRLRR.row).count (-536,0) = 17 ∧
    rotationTest (ant band) 5 = true ∧ rotationTest (ant band) 17 = false :=
  by decide +kernel

end Example
end AtlasFrontier.Short.Through876
