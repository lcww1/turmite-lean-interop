import Short25.Rows
import Short25.Single
import Short26

/-! For the next 25 primitive flexible trajectories, there is exactly one
simultaneous loss and gain, at offset 4 in the period of length 714. -/
namespace AtlasFrontier.Short25
open TurmiteLean.Highways TurmiteLean.Highways.Frontier Short62 Short38 LastFailure LastFailure.Edges
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false
attribute [local irreducible] orbit

def sample := Short26.sample ++ more

theorem pilot_count :
    count first10 = ⟨10,299261,6706,175,178,9,2,7,7,2⟩ ∧
    (first10.map fun r => r.c.delay).sum = 4359 := by decide +kernel

theorem census :
    count more = ⟨25,924623,16888,376,385,21,3,18,16,5⟩ ∧
    more.countP extra = 5 ∧ (more.map fun r => r.c.delay).sum = 10028 ∧
    (more.map wrap).sum = 8 ∧ (more.map pairedCount).sum = 1 ∧
    (more.all fun r => decide (r.c.delay ≤ 1485)) = true :=
  by decide +kernel

theorem combined : uniqueWords sample ∧
    count sample = ⟨151,1930479,93092,2588,2655,95,30,77,86,13⟩ ∧
    (sample.countP fun r => r.contains) = 94 ∧
    sample.countP extra = 27 ∧ (sample.map fun r => r.c.delay).sum = 36978 ∧
    (sample.map wrap).sum = 57 ∧ (sample.map pairedCount).sum = 10 :=
  by decide +kernel

/-- Delays exactly equal to the base period are excluded by both strict
inequalities. Isolate those records explicitly. -/
theorem whole_period :
    ((sample.filter fun r => r.c.delay == r.c.lag).map fun r => r.c.spelling) =
       ["LLRLRLLRRLLLLL","LLLLRLLLRLLLL"] := by decide +kernel

theorem longest (s : Nat) :
    (∃ q v, Good LRLRLRRLRRRLRRR.band.word s q v) ↔ 30714 ≤ s :=
  LRLRLRRLRRRLRRR.proved.any_rectangle s

open LLRRRLLRLLLLR in
theorem pair_at_four : Paired result 4 :=
  locate (xs := path) seg29689 (by decide +kernel) plan[0] plan[1]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

open LLRRRLLRLLLLR Rectangle in
theorem slide :
    (orbit band.word 29693).cell = (-7,-14) ∧
    (orbit band.word 30407).cell = (-12,-19) ∧
    Hull band.word 29693 714 ⟨-11,-29,12,16⟩ ∧
    Hull band.word 29694 714 ⟨-12,-29,13,15⟩ := by
  have walk : Path band.word 29689 714 path := trace_sound seg29689 (by decide +kernel)
  have twice := walk.twice proved.events
  refine ⟨?_,?_,?_,?_⟩
  · exact (walk.2 4 (by decide +kernel)).symm.trans (by decide +kernel)
  · exact (twice.2 718 (by decide +kernel)).symm.trans (by decide +kernel)
  · exact ((Profile.sound (g := plan[0]) (B := broad) twice
      (by decide +kernel)).2.2 4 (by decide) (by decide)).1
  · exact ((Profile.sound (g := plan[1]) (B := broad) twice
      (by decide +kernel)).2.2 5 (by decide) (by decide)).1

theorem exceptional : (more.filter fun r => r.c.boxes + wrap r != r.c.cap) =
    [LLRRRLLRLLLLR.result] := by rfl

variable {r : Record} {f : Nat → Panel}

/-- These equalities hold for any family of tight departure windows.
The predicate on the last line identifies every paired slide exactly. -/
theorem counted (mem : r ∈ more) (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = pairedCount r ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = pairedCount r ∧
    ∀ j, j < r.c.lag →
      (joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1 ↔
       r = LLRRRLLRLLLLR.result ∧ j = 4) := by
  by_cases pair : r = LLRRRLLRLLLLR.result
  · subst r
    have facts : wrap LLRRRLLRLLLLR.result = 0 ∧ pairedCount LLRRRLLRLLLLR.result = 1 :=
      by decide +kernel
    rw [facts.1,facts.2]
    obtain ⟨a,b,c,d⟩ := Short25.single (by decide +kernel) (by decide) pair_at_four h
    exact ⟨a,b,c,fun j lt => by simpa using d j lt⟩
  have eq : r.c.boxes + wrap r = r.c.cap := by
    apply Classical.byContradiction
    intro bad
    have found : r ∈ more.filter (fun t => t.c.boxes + wrap t != t.c.cap) :=
      List.mem_filter.mpr ⟨mem,by simp [bad]⟩
    rw [exceptional,List.mem_singleton] at found
    exact pair found
  have ok : candidate r = false := by
    by_cases c : r.contains = true
    · simp only [wrap,c,ite_true,Nat.add_zero] at eq
      simp [candidate,atCap,eq]
    · simp [candidate,c]
  have a := routine ok f h
  have b := h.balance
  have zero : doubles r.c.word r.c.obs r.c.lag f r.c.lag = 0 := by omega
  have small := grows (r:=r) (f:=f) (show r.c.lag-1 ≤ r.c.lag by omega)
  have clear : pairedCount r = 0 := by unfold pairedCount; omega
  rw [clear]
  refine ⟨a,zero,by omega,?_⟩
  intro j hj
  simp [pair,no_pair (r:=r) zero hj]

theorem decomposition (mem : r ∈ sample) (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = pairedCount r := by
  rcases List.mem_append.mp mem with old | added
  · exact Short26.decomposition old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

end AtlasFrontier.Short25
