import Short2500Wide.Period790488Clear
import Short2500Wide.Period66742Clear

/-! Count panels that need the exact contact calculation after the
directional test. These are counts of mathematical tests, not timings. -/
namespace AtlasFrontier.Short2500Wide
open TurmiteLean TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def remaining (d : Cell) (E : Panel) (parts : List Profile) :=
  parts.countP (fun r => !Prune.past E r.box d)

def work (d : Cell) (E : Panel) (rs : List Rolling.Run) :=
  ((Rolling.parts rs).length,(Rolling.plan rs).length,
   remaining d E (Rolling.parts rs),remaining d E (Rolling.plan rs))

/-- Pieces, sliding runs, remaining pieces and remaining sliding runs. -/
theorem pruning :
    work LLRLRRLLRLLLLLL.band.drift LLRLRRLLRLLLLLL.enclosure LLRLRRLLRLLLLLL.runs =
      (3755,1681,3,16) ∧
    work LRLRLRLRRRRRLLL.band.drift LRLRLRLRRRRRLLL.enclosure LRLRLRLRRRRRLLL.runs =
      (634,297,1,35) := by
  constructor <;> decide +kernel

end AtlasFrontier.Short2500Wide
