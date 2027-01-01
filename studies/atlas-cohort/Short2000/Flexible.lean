import Short2000.Profiles
import Short2000.Entrances
import Short2000.Rows
import Short1600.Flexible

/-! The 381 paths selected by replay length. None of the 17 added
paths has any paired slide, including across the period boundary. -/
namespace AtlasFrontier.Short2000
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
open Short62 (Record)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def sample := Short1600.sample ++ more

theorem census : count more = ⟨17,30581782,11130,304,313,12,4,8,8,1⟩ ∧
    more.countP Entry.extra = 5 ∧ (more.map fun r => r.c.delay).sum = 5380 ∧
    (more.map Entry.wrap).sum = 9 ∧ (more.map Entry.pairedCount).sum = 0 ∧
    (more.all fun r => decide (r.c.delay ≤ 1135)) = true :=
  by decide +kernel

theorem combined : unique sample ∧
    count sample = ⟨381,139465316,506736,8016,8189,254,81,193,212,22⟩ ∧
    sample.countP Entry.contains = 229 ∧
    sample.countP Entry.extra = 71 ∧ (sample.map fun r => r.c.delay).sum = 122851 ∧
    (sample.map Entry.wrap).sum = 152 ∧ (sample.map Entry.pairedCount).sum = 21 ∧
    (sample.countP fun r => 0 < r.pairedCount) = 19 := by
  refine ⟨?_,by decide +kernel⟩
  exact Short1300.unique_append Short1600.combined.1 roster.1 (by decide +kernel)

/-- Maximum delay in these 17 rows. -/
theorem longest (s : Nat) :
    (∃ q v, Good LLLRLRRLRRLLRL.band.word s q v) ↔ 1846643 ≤ s :=
  LLLRLRRLRRLLRL.proved.any_rectangle s

def records := block1 ++ block2 ++ block3 ++ (block4 ++ block5 ++ block6 ++ block7)

theorem recorded : more = records.map liftRecord := by
  simp only [more,first7,later,records,List.map_append]

theorem clean : records.filter Short350.suspect = [] := by rfl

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
    ∀ j, j < r.c.lag → ¬ joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1 := by
  rw [recorded] at mem
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
  have test : Short350.suspect u = false := by
    cases e : Short350.suspect u with
    | false => rfl
    | true =>
      have found := List.mem_filter.mpr ⟨m,e⟩
      simp only [clean,List.not_mem_nil] at found
  have both : Short38.candidate u = false ∧ u.c.boxes + Short38.wrap u = u.c.cap := by
    simpa [Short350.suspect] using test
  have last := Short38.routine both.1 f h
  exact ⟨last,Short18.no_pairs (u:=u) h last both.2⟩

theorem not_last (mem : r ∈ more) (h : r.Windows f) :
    ¬ joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 := by
  intro pair
  have pos := r.positive
  exact (counted mem h).2.2.2 (r.c.lag-1) (by omega)
    (by rw [show r.c.lag-1+1=r.c.lag by omega];exact pair)

theorem decomposition (mem : r ∈ sample) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · exact Short1600.decomposition old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

theorem included (mem : r ∈ sample) : Short16.Included r := by
  rcases List.mem_append.mp mem with old | added
  · exact Short1600.included old
  exact Or.inr (stable added)

end AtlasFrontier.Short2000
