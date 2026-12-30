import Short16.Flexible
import Short30

/-! All 200 flexible paths. The two paired final slides and the one
interruption after a first any-lag success have different witnesses. -/
namespace AtlasFrontier.Short16
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def rows := sample ++ (WrapCases.both ++ [Sample154.selected]).map liftRecord

theorem extended : unique rows ∧
    count rows = ⟨200,10341379,154464,3487,3584,132,40,106,108,14⟩ ∧
    (rows.map fun r => r.c.delay).sum = 53088 ∧
    (rows.map Entry.wrap).sum = 79 ∧ (rows.map Entry.pairedCount).sum = 18 ∧
    (rows.countP fun r => 0 < r.pairedCount) = 16 ∧ rows.countP Entry.extra = 39 :=
  by decide +kernel

variable {r : Entry} {f : Nat → Panel}

private theorem targeted {u : Short62.Record} (mem : u ∈ WrapCases.both ++ [Sample154.selected]) :
    u ∈ Short30.rows := by
  rcases List.mem_append.mp mem with late | gap
  · exact List.mem_append_left _ (List.mem_append_right _ late)
  · exact List.mem_append_right _ gap

theorem balance (mem : r ∈ rows) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases List.mem_append.mp mem with early | later
  · exact decomposition early h
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp later
  exact Short30.balance (targeted m) h

theorem interior (mem : r ∈ sample) (h : r.Windows f) :
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · obtain ⟨u,m,rfl⟩ := List.mem_map.mp old
    exact Short30.interior m h
  exact (counted added h).2.2.1

theorem joint_wrap_iff (mem : r ∈ rows) (h : r.Windows f) :
    joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 ↔
    r ∈ WrapCases.both.map liftRecord := by
  constructor
  · intro hit
    rcases List.mem_append.mp mem with early | later
    · have full := (balance mem h).2
      have prev := interior early h
      have pos := r.positive
      have last : r.c.lag-1+1 = r.c.lag := by omega
      have e := congrArg (doubles r.c.word r.c.obs r.c.lag f) last
      rw [doubles,last,hit] at e
      omega
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp later
    exact List.mem_map.mpr ⟨u,(Short30.joint_wrap_iff (targeted m) h).mp hit,rfl⟩
  · intro late
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp late
    exact (Short30.joint_wrap_iff (targeted (List.mem_append_left _ m)) h).mpr m

theorem passing (mem : r ∈ rows) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔
      r.c.atBox ≤ S ∧ (r = LLRRRLRLRRLLLR.result → S < 101501 ∨ 102013 ≤ S) := by
  apply Included.passes
  rcases List.mem_append.mp mem with early | later
  · exact included early
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp later
  exact Or.inr ⟨u,rfl⟩

theorem only_gap (mem : r ∈ rows) :
    (∃ S, r.c.atBox ≤ S ∧ ¬ ∃ q v, Good r.c.word S q v) ↔
    r = LLRRRLRLRRLLLR.result := by
  constructor
  · rintro ⟨S,lo,failed⟩
    exact Classical.byContradiction fun off =>
      failed ((passing mem S).mpr ⟨lo,fun eq => (off eq).elim⟩)
  · intro eq
    refine ⟨101501,by rw [eq]; decide +kernel,?_⟩
    intro yes
    have bad := ((passing mem 101501).mp yes).2 eq
    omega

theorem gap_in_sample : LLRRRLRLRRLLLR.result ∈ rows := by
  exact List.mem_append_left _ (List.mem_append_right _ ((split _).mpr (Or.inl rfl)))

end AtlasFrontier.Short16
