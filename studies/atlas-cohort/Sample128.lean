import Short26
import WrapCases

/-! A prefix-selected sample of 126 and two cases selected for a joint wrap.
The split matters for the interpretation of these counts. -/
namespace AtlasFrontier.Sample128
open TurmiteLean.Highways.Frontier Short62 Short38 LastFailure LastFailure.Edges
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def rows := Short26.sample ++ WrapCases.both

theorem census : uniqueWords rows ∧
    count rows = ⟨128,4994508,76506,2222,2284,75,28,59,70,8⟩ ∧
    (rows.map fun r => r.c.delay).sum = 27009 ∧
    (rows.map wrap).sum = 51 ∧ (rows.map pairedCount).sum = 11 ∧
    (rows.countP fun r => 0 < pairedCount r) = 10 ∧ rows.countP extra = 23 :=
  by decide +kernel

theorem balance {r : Record} (mem : r ∈ rows) {f : Nat → Panel} (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = pairedCount r := by
  rcases List.mem_append.mp mem with short | long
  · exact Short26.decomposition short h
  have out : r.contains = false := by
    have all : (WrapCases.both.all fun t => !t.contains) = true := by decide +kernel
    simpa using List.all_eq_true.mp all r long
  have a := routine (r := r) (by simp [candidate,out]) f h
  have := h.balance
  unfold pairedCount
  exact ⟨a,by omega⟩

theorem interior {r : Record} (mem : r ∈ Short26.sample) {f : Nat → Panel} (h : Windows r f) :
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = pairedCount r := by
  rcases List.mem_append.mp mem with old | added
  · exact Short38.interior old h
  have pos := r.proof.positive
  have zero := (Short26.sharp added h).2
  have eq := (Short26.decomposition (List.mem_append_right _ added) h).2
  have low := congrArg (doubles r.c.word r.c.obs r.c.lag f)
    (show r.c.lag-1+1 = r.c.lag by omega)
  rw [doubles] at low
  omega

/-- For arbitrary tight windows of each named trajectory, the boundary
slide is paired exactly in the two separately selected cases. -/
theorem joint_wrap_iff {r : Record} (mem : r ∈ rows) {f : Nat → Panel} (h : Windows r f) :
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
  · intro member
    simp only [WrapCases.both,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact (WrapCases.LLRRLLLRLRR.wrap.all f h).2.2.2.1
    · exact (WrapCases.LRRRRLRRRLLRRR.wrap.all f h).2.2.2.1

end AtlasFrontier.Sample128
