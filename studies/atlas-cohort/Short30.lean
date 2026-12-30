import Short30.Flexible
import Sample154

/-! 181 paths selected by the short replay cutoffs, followed by the
two joint wraps and the earlier targeted gap return. -/
namespace AtlasFrontier.Short30
open TurmiteLean.Highways.Frontier Short62 Short38 LastFailure LastFailure.Edges
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def rows := sample ++ WrapCases.both ++ [Sample154.selected]

theorem extended : uniqueWords rows ∧
    count rows = ⟨184,8575826,136660,3182,3268,120,37,96,102,14⟩ ∧
    (rows.map fun r => r.c.delay).sum = 50157 ∧
    (rows.map wrap).sum = 72 ∧ (rows.map pairedCount).sum = 14 ∧
    (rows.countP fun r => 0 < pairedCount r) = 13 ∧ rows.countP extra = 35 :=
  by decide +kernel

variable {r : Record} {f : Nat → Panel}

theorem balance (mem : r ∈ rows) (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = pairedCount r := by
  rcases List.mem_append.mp mem with first | gap
  · rcases List.mem_append.mp first with early | late
    · exact decomposition early h
    · exact Short25.balance (List.mem_append_right _ late) h
  · exact Sample154.balance (List.mem_append_right _ gap) h

theorem interior (mem : r ∈ sample) (h : Windows r f) :
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = pairedCount r := by
  rcases List.mem_append.mp mem with old | added
  · exact Short25.interior old h
  · exact (counted added h).2.2.1

theorem joint_wrap_iff (mem : r ∈ rows) (h : Windows r f) :
    joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 ↔
    r ∈ WrapCases.both := by
  rcases List.mem_append.mp mem with first | gap
  · rcases List.mem_append.mp first with early | late
    · constructor
      · intro atEnd
        have full := (balance mem h).2
        have prev := interior early h
        have pos := r.proof.positive
        have last : r.c.lag-1+1 = r.c.lag := by omega
        have e := congrArg (doubles r.c.word r.c.obs r.c.lag f) last
        rw [doubles,last,atEnd] at e
        omega
      · intro long
        exact (Short25.joint_wrap_iff (List.mem_append_right _ long) h).mpr long
    · exact Short25.joint_wrap_iff (List.mem_append_right _ late) h
  · exact Sample154.joint_wrap_iff (List.mem_append_right _ gap) h

end AtlasFrontier.Short30
