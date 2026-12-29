import Frontier1296.Coverage
import Frontier1296.Residue
import Frontier1296.Spacing

/-! Consolidated results through lag 1296. The record list contains the
prepared proofs. Numerical entry tests supply no proof terms here. -/
namespace AtlasFrontier.Short.Through1296
open TurmiteInterop
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem all_classified (r : Record) (_ : r ∈ combined) :
    Classified r.band (PowerTransfer.state (r.band.expand r.start))
      0 r.period r.minimum r.flex ∧
    (r.Hit → Classified r.band blank r.clock r.period r.minimum r.flex) :=
  ⟨r.panel,r.from_blank⟩

/-- The actual longest control is in the new schedule. Its smaller endpoint
encoding can be used in the same remaining obligation. -/
theorem compact_resume {w : Window} (mem : (longWalk,w) ∈ plans)
    (rest : Remaining longWalk.row w
      (SparseReplay.decode Octa.LLRRRRLRRLRLRLRR.tight Octa.LLRRRRLRRLRLRLRR.reduced)
      (longWalk.row.clock-524288)) :
    Classified longWalk.row.band blank longWalk.row.clock
      longWalk.row.period longWalk.row.minimum longWalk.row.flex := by
  apply resume_plan mem
  rw [← Octa.LLRRRRLRRLRLRLRR.same_state] at rest
  exact rest

theorem scheduled_control : ∃ w, (longWalk,w) ∈ plans := by
  have inside : 238 < plans.length := by
    have h := congrArg List.length paired
    rw [List.length_map, horizons.1] at h
    omega
  exact ⟨plans[238].2, List.getElem_mem inside⟩

end AtlasFrontier.Short.Through1296
