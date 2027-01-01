import Short2500.Rows
import Short2000.Flexible

/-! The 396 walks selected by replay costs and the standard period range.
The period-220 walk needs a first-success entry. Its changing final boundary
spends the entire deficit. -/
namespace AtlasFrontier.Short2500
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
open Short62 (Record)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def sample := Short2000.sample ++ more

theorem census : count more = ⟨15,33910205,15216,304,311,12,2,11,8,1⟩ ∧
    more.countP Entry.extra = 4 ∧ (more.map fun r => r.c.delay).sum = 5497 ∧
    (more.map Entry.wrap).sum = 6 ∧ (more.map Entry.pairedCount).sum = 1 ∧
    (more.all fun r => decide (r.c.delay ≤ 2272)) = true :=
  by decide +kernel

theorem combined : unique sample ∧
    count sample = ⟨396,173375521,521952,8320,8500,266,83,204,220,23⟩ ∧
    sample.countP Entry.contains = 238 ∧
    sample.countP Entry.extra = 75 ∧ (sample.map fun r => r.c.delay).sum = 128348 ∧
    (sample.map Entry.wrap).sum = 158 ∧ (sample.map Entry.pairedCount).sum = 22 ∧
    (sample.countP fun r => 0 < r.pairedCount) = 20 := by
  refine ⟨?_,by decide +kernel⟩
  exact Short1300.unique_append Short2000.combined.1 roster.1 (by decide +kernel)

theorem longest (s : Nat) :
    (∃ q v, Good LLRRRLRLRLLLLRLR.band.word s q v) ↔ 2492217 ≤ s :=
  LLRRRLRLRLLLLRLR.proved.any_rectangle s

def records := block1 ++ block2 ++ block3 ++ (block4 ++ block5 ++ block6)

variable {r : Entry} {f : Nat → Panel}

theorem cases_of_mem : r ∈ more ↔ r ∈ records.map liftRecord ∨ r = LLRLRLLLLRLRLR.result := by
  simp only [more,first7,later,records,List.map_append,List.mem_append,block4,
    List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil]
  grind

theorem new_pass (mem : r ∈ more) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔
      r.c.atBox ≤ S ∧ (r = LLRLRLLLLRLRLR.result → S < 2261597 ∨ 2261729 ≤ S) := by
  by_cases eq : r = LLRLRLLLLRLRLR.result
  · subst r
    simp only [eq_self,true_implies]
    exact LLRLRLLLLRLRLR.passing S
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ((cases_of_mem.mp mem).resolve_right eq)
  simp only [eq,false_implies,and_true]
  exact u.exact S

open LRRRRLRRRLLRR in
theorem at16 : Short38.Paired result 16 :=
  Short38.locate (xs := path) seg2283784 (by decide +kernel) plan[0] plan[1]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

open LRRRRLRRRLLRR in
/-- The paired slide occurs 48 moves before the first rectangle. -/
theorem before_pass (h : Short38.Windows result f) :
    joint band.word 240 2283800 (f 16) (f 17) = 1 ∧
      ¬ ∃ q v, Good band.word 2283800 q v :=
  ⟨at16 f h,fun ok => (by decide : ¬ 2283848 ≤ 2283800) ((result.exact _).mp ok)⟩

theorem exceptions : records.filter Short350.suspect = [LRRRRLRRRLLRR.result] := by rfl

theorem ordinary {u : Record} (mem : u ∈ records) (h : Short38.Windows u f) :
    changed (f (u.c.lag-1)) (f u.c.lag) = Short38.wrap u ∧
    doubles u.c.word u.c.obs u.c.lag f u.c.lag = Short38.pairedCount u ∧
    doubles u.c.word u.c.obs u.c.lag f (u.c.lag-1) = Short38.pairedCount u := by
  cases test : Short350.suspect u with
  | false =>
    have both : Short38.candidate u = false ∧ u.c.boxes + Short38.wrap u = u.c.cap := by
      simpa [Short350.suspect] using test
    have last := Short38.routine both.1 f h
    obtain ⟨b,c,_⟩ := Short18.no_pairs (u:=u) h last both.2
    exact ⟨last,b,c⟩
  | true =>
    have found := List.mem_filter.mpr ⟨mem,test⟩
    rw [exceptions,List.mem_singleton] at found
    subst u
    obtain ⟨a,b,c,_⟩ := Short25.single (by decide +kernel) (by decide) at16 h
    exact ⟨a,b,c⟩

namespace LLRLRLLLLRLRLR

theorem last_change (h : result.Windows f) : changed (f 219) (f 220) = 1 := by
  have last : f 220 = Edges.moved band.drift plan[0].box :=
    periodic result.positive (w := result.c.word) (T := result.c.obs)
      (fun t ht => congrArg Reading.cell (result.events t ht))
      result.tight (h result.c.lag (Nat.le_refl _))
  have prev : f 219 = plan[7].box :=
    Short38.same result.positive (h 219 (by decide))
      ((Profile.sound (g := plan[7]) (B := broad) (traced.twice observations)
        (by decide +kernel)).2.2 219 (by decide) (by decide)).1
  rw [prev,last]
  decide +kernel

end LLRLRLLLLRLRLR

theorem counted (mem : r ∈ more) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount := by
  rcases cases_of_mem.mp mem with regular | rfl
  · obtain ⟨u,m,rfl⟩ := List.mem_map.mp regular
    exact ordinary m h
  have last := LLRLRLLLLRLRLR.last_change h
  have e := LLRLRLLLLRLRLR.result.accounting h
  change 8 + changed (f 219) (f 220) + doubles LLRLRLLLLRLRLR.band.word 2261509 220 f 220 = 9 at e
  have z : doubles LLRLRLLLLRLRLR.band.word 2261509 220 f 220 = 0 := by omega
  refine ⟨last,z,?_⟩
  rw [show (220 : Nat) = 219+1 from rfl] at z
  rw [doubles] at z
  exact (Nat.add_eq_zero_iff.mp z).1

theorem not_last (mem : r ∈ more) (h : r.Windows f) :
    ¬ joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 := by
  have pos := r.positive
  obtain ⟨_,b,c⟩ := counted mem h
  have split : doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1+1) = r.pairedCount := by
    rw [show r.c.lag-1+1=r.c.lag by omega,b]
  rw [doubles,show r.c.lag-1+1=r.c.lag by omega] at split
  omega

theorem decomposition (mem : r ∈ sample) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · exact Short2000.decomposition old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

end AtlasFrontier.Short2500
