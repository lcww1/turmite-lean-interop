import Frontier24504
import Frontier24504.Bounds

/-! Finite observation windows proposed by the independent replay.
The kernel checks all ray cutoffs. Bounds on actual writes and the
observed pose and phases still require evidence from the blank orbit. -/
namespace AtlasFrontier.Short.Through24504
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def reports := rows.zip windows

theorem cutoffs : reports.length = 2 ∧
    reports.all (fun x => x.2.finished x.1.band) = true := by decide +kernel

theorem finite_check {r : Record} {w : Window} (mem : (r,w) ∈ reports)
    (bounds : w.bounded r.band r.clock) :
    r.Hit ↔ w.compare r.band r.start r.clock :=
  Window.entry_iff (List.all_eq_true.mp cutoffs.2 (r,w) mem) bounds

theorem finite_classification {r : Record} {w : Window} (mem : (r,w) ∈ reports)
    (bounds : w.bounded r.band r.clock) (read : w.compare r.band r.start r.clock) :
    Classified r.band TurmiteInterop.blank r.clock r.period r.minimum r.flex :=
  r.from_blank ((finite_check mem bounds).mpr read)

end AtlasFrontier.Short.Through24504
