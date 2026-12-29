import Frontier576.Costs
import Reuse.LLRRRRLRRLRLRLRR
import TurmiteInterop.CheckpointPlanner

/-! Check the single-pass planner on 77 short inputs and the 64 new
checkpoints of the longer example. Check an alternative encoding of
the same continuation independently of the shared full replay. -/
namespace AtlasFrontier.Short.Through576
open TurmiteInterop.CheckpointReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem same_plans : proposed.all (fun p => (plan p.1).bits == p.2) = true :=
  by decide +kernel

namespace Longer
open AtlasFrontier.Reuse.LLRRRRLRRLRLRLRR
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)

def endpoints : List Checkpoint :=
  [.full at16640,.full at16896,.full at17152,.full at17408,
   .full at17664,.full at17920,.full at18176,.full at18432,
   .full at18688,.full at18944,.full at19200,.full at19456,
   .full at19712,.full at19968,.full at20224,.full at20480,
   .full at20736,.full at20992,.full at21248,.full at21504,
   .full at21760,.full at22016,.full at22272,.full at22528,
   .full at22784,.full at23040,.full at23296,.full at23552,
   .full at23808,.full at24064,.full at24320,.full at24576,
   .full at24832,.full at25088,.full at25344,.full at25600,
   .full at25856,.full at26112,.full at26368,.full at26624,
   .full at26880,.full at27136,.full at27392,.full at27648,
   .full at27904,.full at28160,.full at28416,.full at28672,
   .full at28928,.full at29184,.full at29440,.full at29696,
   .full at29952,.full at30208,.full at30464,.full at30720,
   .full at30976,.full at31232,.full at31488,.full at31744,
   .full at32000,.full at32256,.full at32512,.full at32768]

def costs : List (Nat × Nat) :=
  [(4,9),(3,9),(5,9),(3,9),(4,9),(4,9),(6,9),(4,9),
   (4,9),(4,9),(2,9),(3,9),(3,9),(4,9),(3,9),(2,9),
   (4,9),(4,9),(4,9),(3,9),(4,9),(4,9),(2,9),(5,9),
   (2,9),(4,9),(4,9),(4,9),(4,9),(4,9),(4,9),(4,9),
   (6,9),(3,9),(4,9),(4,9),(5,9),(6,9),(3,9),(4,9),
   (4,9),(4,9),(2,9),(3,9),(4,9),(2,9),(4,9),(4,9),
   (2,9),(1,9),(3,9),(1,9),(6,9),(3,9),(3,9),(4,9),
   (4,9),(4,9),(4,9),(3,9),(2,9),(4,9),(4,9),(3,9)]

theorem actual_costs : prices at16384 endpoints = costs := by decide +kernel

theorem scores :
    costs.length = 64 ∧ supplied endpoints = 576 ∧ (plan costs).values = 405 ∧
    (plan costs).relative = 30 := by decide +kernel

theorem minimum (ys : List Bool) (ok : Legal ys) (len : ys.length = 64) :
    405 ≤ charge (prices at16384 endpoints) ys ∧
    (405 = charge (prices at16384 endpoints) ys → 30 ≤ patches ys) := by
  have h := (plan_best costs).least ys ok (len.trans scores.1.symm) (by simp)
  unfold Choice.beats at h
  rw [scores.2.2.1,scores.2.2.2] at h
  rwa [actual_costs]

def alternative : List Checkpoint :=
  encode at16384 ((plan costs).bits.zip (endpoints.map (nextState at16384)))

theorem encoded :
    layout alternative = (plan costs).bits ∧ supplied alternative = 405 ∧
    prices at16384 alternative = costs ∧ finish at16384 alternative = at32768 :=
  by decide +kernel

set_option maxHeartbeats 384000000 in
theorem checked : CheckpointReplay.chain Reuse.LLRRRRLRRLRLRLRR.grid (ant band) at16384 256 alternative = true :=
  by decide +kernel

theorem replay : Segment Reuse.LLRRRRLRRLRLRLRR.grid (ant band) initial at32768 32768 := by
  have h := CheckpointReplay.resume part16384 checked
  rw [encoded.2.2.2,show alternative.length = 64 by decide +kernel] at h
  exact h

end Longer
end AtlasFrontier.Short.Through576
