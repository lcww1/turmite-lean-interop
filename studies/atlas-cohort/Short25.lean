import Short25.Flexible
import Sample128

/-! The 151 prefix-selected flexible paths and two deliberately chosen
boundary cases. The rigid test and conditional cases stay separate. -/
namespace AtlasFrontier.Short25
open TurmiteLean.Highways.Frontier Short62 Short38 LastFailure LastFailure.Edges
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def rows := sample ++ WrapCases.both

theorem extended : uniqueWords rows ∧
    count rows = ⟨153,5919131,93394,2598,2669,96,31,77,86,13⟩ ∧
    (rows.map fun r => r.c.delay).sum = 37037 ∧
    (rows.map wrap).sum = 59 ∧ (rows.map pairedCount).sum = 12 ∧
    (rows.countP fun r => 0 < pairedCount r) = 11 ∧ rows.countP extra = 28 :=
  by decide +kernel

variable {r : Record} {f : Nat → Panel}

theorem balance (mem : r ∈ rows) (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = pairedCount r := by
  rcases List.mem_append.mp mem with short | long
  · exact decomposition short h
  · exact Sample128.balance (List.mem_append_right _ long) h

theorem interior (mem : r ∈ sample) (h : Windows r f) :
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = pairedCount r := by
  rcases List.mem_append.mp mem with old | added
  · exact Sample128.interior old h
  · exact (counted added h).2.2.1

theorem joint_wrap_iff (mem : r ∈ rows) (h : Windows r f) :
    joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 ↔
    r ∈ WrapCases.both := by
  constructor
  · intro atEnd
    rcases List.mem_append.mp mem with early | late
    · have all := (balance mem h).2
      have prev := interior early h
      have pos := r.proof.positive
      have last : r.c.lag-1+1 = r.c.lag := by omega
      have e := congrArg (doubles r.c.word r.c.obs r.c.lag f) last
      rw [doubles,last,atEnd] at e
      omega
    · exact late
  · intro long
    exact (Sample128.joint_wrap_iff (List.mem_append_right _ long) h).mpr long

end AtlasFrontier.Short25
