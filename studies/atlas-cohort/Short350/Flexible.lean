import Short350.Rows
import Short19.Flexible

/-! The 260 paths selected by replay length. The new paths have nine
changing last slides and one interior pair, on the slide into the first
successful rectangle. -/
namespace AtlasFrontier.Short350
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
open Short62 (Record)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def sample := Short19.sample ++ more

theorem census : count more = ⟨26,7807138,73698,516,526,18,6,12,16,1⟩ ∧
    more.countP Entry.extra = 3 ∧ (more.map fun r => r.c.delay).sum = 7044 ∧
    (more.map Entry.wrap).sum = 9 ∧ (more.map Entry.pairedCount).sum = 1 ∧
    (more.all fun r => decide (r.c.delay ≤ 1412)) = true :=
  by decide +kernel

theorem combined : unique sample ∧
    count sample = ⟨260,20266704,252012,4565,4684,174,57,132,144,15⟩ ∧
    sample.countP Entry.contains = 158 ∧
    sample.countP Entry.extra = 45 ∧ (sample.map fun r => r.c.delay).sum = 63333 ∧
    (sample.map Entry.wrap).sum = 102 ∧ (sample.map Entry.pairedCount).sum = 17 ∧
    (sample.countP fun r => 0 < r.pairedCount) = 15 :=
  by decide +kernel

/-- Maximum delay in these 26 rows. -/
theorem longest (s : Nat) :
    (∃ q v, Good LLRLLLRLLRLLRLRL.band.word s q v) ↔ 311891 ≤ s :=
  LLRLLLRLLRLLRLRL.proved.any_rectangle s

def records := block1 ++ block2 ++ block3 ++ block4 ++ (block5 ++ block6 ++ block7 ++ block8 ++ block9)

theorem recorded : more = records.map liftRecord := by
  simp only [more,first13,later,records,List.map_append]

open LRRRRLRRRLLRRRLR in
theorem at407 : Short38.Paired result 407 :=
  Short38.locate (xs := path) seg320393 (by decide +kernel) plan[5] plan[6]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

def suspect (u : Record) :=
  Short38.candidate u || u.c.boxes + Short38.wrap u != u.c.cap

theorem exception : records.filter suspect = [LRRRRLRRRLLRRRLR.result] := by rfl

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
        0 < r.pairedCount ∧ j+1 = r.c.delay) := by
  rw [recorded] at mem
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
  cases test : suspect u with
  | false =>
    have both : Short38.candidate u = false ∧ u.c.boxes + Short38.wrap u = u.c.cap := by
      simpa [suspect] using test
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
    rw [exception,List.mem_singleton] at found
    subst u
    obtain ⟨a,b,c,d⟩ := Short25.single (by decide +kernel) (by decide) at407 h
    refine ⟨a,b,c,fun j hj => ?_⟩
    exact (d j hj).trans (show j = 407 ↔ 0 < 1 ∧ j+1=408 by omega)

/-- On the new paths any joint slide necessarily crosses the threshold.
The quantification over successful lags is unrestricted. -/
theorem first_after_joint (mem : r ∈ more) (h : r.Windows f) {j : Nat} (lt : j < r.c.lag)
    (both : joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1) :
    r.c.obs+j+1 = r.c.atBox ∧ ∀ S, (∃ q v, Good r.c.word S q v) ↔ r.c.obs+j < S := by
  obtain ⟨_,eq⟩ := ((counted mem h).2.2.2 j lt).mp both
  have time : r.c.obs+j+1 = r.c.atBox :=
    (Nat.add_assoc _ _ _).trans (congrArg (r.c.obs + ·) eq)
  refine ⟨time,fun S => ?_⟩
  rw [permanent mem S,← time]
  omega

theorem not_last (mem : r ∈ more) (h : r.Windows f) :
    ¬ joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 := by
  have check : (more.all fun s => decide (0 < s.pairedCount → s.c.delay < s.c.lag)) = true :=
    by decide +kernel
  have earlier := of_decide_eq_true (List.all_eq_true.mp check r mem)
  have pos := r.positive
  have loc := (counted mem h).2.2.2 (r.c.lag-1) (by omega)
  rw [show r.c.lag-1+1=r.c.lag by omega] at loc
  intro pair
  obtain ⟨yes,eq⟩ := loc.mp pair
  have := earlier yes
  omega

theorem decomposition (mem : r ∈ sample) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · exact Short19.decomposition old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

theorem included (mem : r ∈ sample) : Short16.Included r := by
  rcases List.mem_append.mp mem with old | added
  · exact Short19.included old
  exact Or.inr (stable added)

end AtlasFrontier.Short350
