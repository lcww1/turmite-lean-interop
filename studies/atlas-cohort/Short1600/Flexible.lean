import Short1600.Rows
import Short1600.Stripe
import Short1600.Profiles
import Short508.Interior
import Short1300.Flexible

/-! The 364 paths selected by replay length. Of the twenty new paths, two
have paired slides. Both joint changes occur after first success. -/
namespace AtlasFrontier.Short1600
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
open Short62 (Record)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def sample := Short1300.sample ++ more

theorem census : count more = ⟨20,28740189,43600,613,624,12,5,7,9,3⟩ ∧
    more.countP Entry.extra = 4 ∧ (more.map fun r => r.c.delay).sum = 8665 ∧
    (more.map Entry.wrap).sum = 9 ∧ (more.map Entry.pairedCount).sum = 2 ∧
    (more.all fun r => decide (r.c.delay ≤ 4073)) = true :=
  by decide +kernel

theorem combined : unique sample ∧
    count sample = ⟨364,108883534,495606,7712,7876,242,77,185,204,21⟩ ∧
    sample.countP Entry.contains = 221 ∧
    sample.countP Entry.extra = 66 ∧ (sample.map fun r => r.c.delay).sum = 117471 ∧
    (sample.map Entry.wrap).sum = 143 ∧ (sample.map Entry.pairedCount).sum = 21 ∧
    (sample.countP fun r => 0 < r.pairedCount) = 19 := by
  refine ⟨?_,by decide +kernel⟩
  exact Short1300.unique_append Short1300.combined.1 roster.1 (by decide +kernel)

/-- Maximum delay in these 20 rows. -/
theorem longest (s : Nat) :
    (∃ q v, Good LLRRRLRRRLRLLL.band.word s q v) ↔ 1328507 ≤ s :=
  LLRRRLRRRLRLLL.proved.any_rectangle s

def records := block1 ++ block2 ++ block3 ++ block4 ++ (block5 ++ block6 ++ block7 ++ block8)

theorem recorded : more = records.map liftRecord := by
  simp only [more,first10,later,records,List.map_append]

open LLRRRLRRRRRLR in
theorem at133 : Short38.Paired result 133 :=
  Short38.locate (xs := path) seg1493670 (by decide +kernel) plan[5] plan[6]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

open LLRRLRLRLLLRRL in
theorem at1418 : Short38.Paired result 1418 :=
  Short38.locate (xs := path) seg1561611 (by decide +kernel) plan[34] plan[35]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem exceptions :
    records.filter Short350.suspect = [LLRRRLRRRRRLR.result,LLRRLRLRLLLRRL.result] := by rfl

/-- Only used when a pair occurs. -/
def offset (r : Entry) := if r.c.lag = 216 then 133 else 1418

variable {r : Entry} {f : Nat → Panel}

theorem stable (mem : r ∈ more) : ∃ u, r = liftRecord u := by
  rw [recorded] at mem
  obtain ⟨u,_,e⟩ := List.mem_map.mp mem
  exact ⟨u,e.symm⟩

theorem permanent (mem : r ∈ more) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S := by
  obtain ⟨u,rfl⟩ := stable mem
  exact u.exact S

theorem counted (mem : r ∈ more) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount ∧
    ∀ j, j < r.c.lag →
      (joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1 ↔
        0 < r.pairedCount ∧ j = offset r) := by
  rw [recorded] at mem
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
  cases test : Short350.suspect u with
  | false =>
    have both : Short38.candidate u = false ∧ u.c.boxes + Short38.wrap u = u.c.cap := by
      simpa [Short350.suspect] using test
    have last := Short38.routine both.1 f h
    obtain ⟨b,c,no⟩ := Short18.no_pairs (u:=u) h last both.2
    have zero : (liftRecord u).pairedCount = 0 := by
      change u.c.cap - u.c.boxes - Short38.wrap u = 0
      omega
    refine ⟨last,b,c,fun j hj => ?_⟩
    rw [zero]
    exact iff_of_false (no j hj) (fun z => Nat.lt_irrefl 0 z.1)
  | true =>
    have found := List.mem_filter.mpr ⟨m,test⟩
    simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl
    · obtain ⟨a,b,c,d⟩ := Short25.single (by decide +kernel) (by decide) at133 h
      refine ⟨a,b,c,fun j hj => ?_⟩
      exact (d j hj).trans (show j = 133 ↔ 0 < 1 ∧ j = 133 by omega)
    obtain ⟨a,b,c,d⟩ := Short25.single (by decide +kernel) (by decide) at1418 h
    refine ⟨a,b,c,fun j hj => ?_⟩
    exact (d j hj).trans (show j = 1418 ↔ 0 < 1 ∧ j = 1418 by omega)

/-- On these paths each paired slide lies strictly inside the period and
the departing window already passes, even at the least lag. -/
theorem after_pass (mem : r ∈ more) (h : r.Windows f) {j : Nat} (lt : j < r.c.lag)
    (both : joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1) :
    j+1 < r.c.lag ∧ r.c.atBox < r.c.obs+j ∧
      Good r.c.word (r.c.obs+j) r.c.lag r.c.drift := by
  have check : (more.all fun s => decide
      (0 < s.pairedCount → s.c.delay < offset s ∧ offset s + 1 < s.c.lag)) = true :=
    by decide +kernel
  obtain ⟨yes,rfl⟩ := ((counted mem h).2.2.2 j lt).mp both
  obtain ⟨passed,bound⟩ := of_decide_eq_true (List.all_eq_true.mp check r mem) yes
  have lower : r.c.atBox < r.c.obs + offset r := Nat.add_lt_add_left passed _
  refine ⟨bound,lower,?_⟩
  obtain ⟨u,rfl⟩ := stable mem
  exact (u.proof.rectangle _).mpr (Nat.le_of_lt lower)

theorem not_last (mem : r ∈ more) (h : r.Windows f) :
    ¬ joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 := by
  intro pair
  have pos := r.positive
  have t := after_pass mem h (j:=r.c.lag-1) (by omega)
    (by rw [show r.c.lag-1+1=r.c.lag by omega];exact pair)
  have := t.1
  omega

theorem decomposition (mem : r ∈ sample) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · exact Short1300.decomposition old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

theorem included (mem : r ∈ sample) : Short16.Included r := by
  rcases List.mem_append.mp mem with old | added
  · exact Short1300.included old
  exact Or.inr (stable added)

end AtlasFrontier.Short1600
