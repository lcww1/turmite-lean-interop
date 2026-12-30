import Short16.Pairs
import Short16.Period46
import Short30.Flexible

/-! All 16 new flexible paths, and the combined 197 selected by prefix
length. The delay in these summaries always ends at the first success. -/
namespace AtlasFrontier.Short16
open TurmiteLean.Highways.Frontier Short62 Short38 LastFailure LastFailure.Edges
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def sample := Short30.sample.map liftRecord ++ more

theorem census :
    count more = ⟨16,1765553,17804,305,316,12,3,10,6,0⟩ ∧
    more.countP Entry.extra = 4 ∧ (more.map fun r => r.c.delay).sum = 2931 ∧
    (more.map Entry.wrap).sum = 7 ∧ (more.map Entry.pairedCount).sum = 4 ∧
    (more.all fun r => decide (r.c.delay ≤ 932 ∧ r.c.delay < r.c.lag)) = true :=
  by decide +kernel

theorem combined : unique sample ∧
    count sample = ⟨197,5792479,154064,3472,3565,130,39,105,107,14⟩ ∧
    sample.countP Entry.contains = 120 ∧
    sample.countP Entry.extra = 38 ∧ (sample.map fun r => r.c.delay).sum = 52956 ∧
    (sample.map Entry.wrap).sum = 77 ∧ (sample.map Entry.pairedCount).sum = 16 ∧
    (sample.countP fun r => 0 < r.pairedCount) = 14 :=
  by decide +kernel

theorem longest (s : Nat) :
    (∃ q v, Good LLLLLRRRRRLLL.band.word s q v) ↔ 103047 ≤ s :=
  LLLLLRRRRRLLL.proved.any_rectangle s

variable {r : Entry} {f : Nat → Panel}

theorem decomposition (mem : r ∈ sample) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · obtain ⟨u,m,rfl⟩ := List.mem_map.mp old
    exact Short30.decomposition m h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

/-- The additional word certifies a gap. The other entries come from
records carrying the stronger final-interval proof. -/
def Included (s : Entry) :=
  s = LLRRRLRLRRLLLR.result ∨ ∃ u, s = liftRecord u

theorem included (mem : r ∈ sample) : Included r := by
  rcases List.mem_append.mp mem with old | added
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp old
    exact Or.inr ⟨u,rfl⟩
  rcases (split r).mp added with special | stable
  · exact Or.inl special
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp stable
  exact Or.inr ⟨u,rfl⟩

theorem distinct (u : Record) : liftRecord u ≠ LLRRRLRLRRLLLR.result := by
  intro eq
  have stable (s : Entry) (e : s = liftRecord u) :
      ∀ S, s.c.atBox ≤ S → ∃ q v, Good s.c.word S q v := by
    subst s
    exact fun S => (u.proof.any_rectangle S).mpr
  have bad := (LLRRRLRLRRLLLR.passing 101501).mp
    (stable _ eq.symm 101501 (by decide +kernel))
  omega

theorem Included.passes (h : Included r) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔
      r.c.atBox ≤ S ∧ (r = LLRRRLRLRRLLLR.result → S < 101501 ∨ 102013 ≤ S) := by
  rcases h with rfl|⟨u,rfl⟩
  · simp only [eq_self,true_implies]
    exact LLRRRLRLRRLLLR.passing S
  have clean : liftRecord u ≠ LLRRRLRLRRLLLR.result := distinct u
  simp only [clean,false_implies,and_true]
  exact u.proof.any_rectangle S

end AtlasFrontier.Short16
