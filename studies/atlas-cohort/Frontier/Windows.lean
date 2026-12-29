import Frontier

/-! Finite observation windows proposed by the independent replay.
The kernel checks all ray cutoffs. Bounds on actual writes and the
observed pose and phases still require evidence from the blank orbit. -/
namespace AtlasFrontier
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def windows : List Window := [
  LLRRLLRLLLLR.window,
  LLLRLLRRRLRR.window,
  ⟨⟨-578,-567,1166,1144⟩,92⟩,
  ⟨⟨-393,-341,767,681⟩,11⟩,
  ⟨⟨-1046,-1106,1962,2111⟩,140⟩,
  ⟨⟨-817,-810,1593,1627⟩,116⟩,
  ⟨⟨-1701,-1764,3415,3658⟩,40⟩,
  ⟨⟨-1022,-942,1971,1908⟩,18⟩,
  ⟨⟨-1512,-1443,3079,2881⟩,67⟩,
  ⟨⟨-803,-635,1556,1427⟩,8⟩,
  ⟨⟨-643,-603,1234,1188⟩,32⟩,
  ⟨⟨-696,-564,1301,1181⟩,74⟩,
  ⟨⟨-829,-796,1703,1634⟩,138⟩,
  ⟨⟨-1585,-1687,3245,3298⟩,80⟩,
  ⟨⟨-553,-593,1081,1110⟩,4⟩,
  ⟨⟨-682,-737,1458,1479⟩,7⟩,
  ⟨⟨-960,-1062,1792,1944⟩,21⟩,
  ⟨⟨-1256,-1242,2466,2444⟩,141⟩,
  ⟨⟨-1144,-1139,2313,2329⟩,97⟩,
  ⟨⟨-388,-384,804,794⟩,47⟩]

def reports := cases.zip windows

theorem cutoffs : reports.length = 20 ∧
    reports.all (fun x => x.2.finished x.1.band) = true := by decide +kernel

theorem finite_check {r : Record} {w : Window} (mem : (r,w) ∈ reports)
    (bounds : w.bounded r.band r.clock) :
    r.Hit ↔ w.compare r.band r.start r.clock :=
  Window.entry_iff (List.all_eq_true.mp cutoffs.2 (r,w) mem) bounds

theorem finite_classification {r : Record} {w : Window} (mem : (r,w) ∈ reports)
    (bounds : w.bounded r.band r.clock) (read : w.compare r.band r.start r.clock) :
    Classified r.band TurmiteInterop.blank r.clock r.period r.minimum r.flex :=
  r.from_blank ((finite_check mem bounds).mpr read)

end AtlasFrontier
