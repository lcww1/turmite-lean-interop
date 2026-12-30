import Short26.Rows
import Short38

/-! The next 26 primitive flexible words chosen by prefix length. -/
namespace AtlasFrontier.Short26
open TurmiteLean.Highways TurmiteLean.Highways.Frontier Short62 Short38 LastFailure LastFailure.Edges
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false
attribute [local irreducible] orbit

def sample := hundred ++ more

theorem pilot_count :
    count first14 = ⟨14,244359,8336,202,206,7,3,5,10,3⟩ ∧
    (first14.map fun r => r.c.delay).sum = 6816 := by decide +kernel

theorem census :
    count more = ⟨26,512590,26442,546,554,15,6,10,18,5⟩ ∧
    more.countP extra = 2 ∧ (more.map fun r => r.c.delay).sum = 15529 ∧
    (more.all fun r => decide (r.c.delay ≤ 6425 ∧ r.c.boxes + wrap r = r.c.cap)) = true :=
  by decide +kernel

theorem combined : uniqueWords sample ∧
    count sample = ⟨126,1005856,76204,2212,2270,74,27,59,70,8⟩ ∧
    (sample.countP fun r => r.contains) = 77 ∧
    sample.countP extra = 22 ∧ (sample.map fun r => r.c.delay).sum = 26950 ∧
    (sample.map pairedCount).sum = 9 := by decide +kernel

theorem longest (s : Nat) :
    (∃ q v, Good LLRRRLRLLRLLLR.band.word s q v) ↔ 22846 ≤ s :=
  LLRRRLRLLRLLLR.proved.any_rectangle s

theorem sharp {r : Record} (mem : r ∈ more) {f : Nat → Panel} (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = 0 := by
  have eq := (of_decide_eq_true (List.all_eq_true.mp census.2.2.2 r mem)).2
  have ok : candidate r = false := by
    by_cases c : r.contains = true
    · simp only [wrap,c,ite_true,Nat.add_zero] at eq
      simp [candidate,atCap,eq]
    · simp [candidate,c]
  have a := routine ok f h
  have b := h.balance
  exact ⟨a, by omega⟩

theorem decomposition {r : Record} (mem : r ∈ sample) {f : Nat → Panel} (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = pairedCount r := by
  rcases List.mem_append.mp mem with old | added
  · exact breakdown old h
  obtain ⟨a,b⟩ := sharp added h
  have := h.balance
  unfold pairedCount
  exact ⟨a,by omega⟩

end AtlasFrontier.Short26
