import Short1300.Strict
import Short1300.Oblique
import Short1300.Diagonal
import Short1300.Rows
import ShortMillion.Flexible

/-! The 344 paths selected by replay length. None of the 17 added
paths has any paired slide, including across the period boundary. -/
namespace AtlasFrontier.Short1300
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
open Short62 (Record)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def sample := ShortMillion.sample ++ more

theorem census : count more = ⟨17,19410841,71292,712,717,14,3,11,12,0⟩ ∧
    more.countP Entry.extra = 2 ∧ (more.map fun r => r.c.delay).sum = 10248 ∧
    (more.map Entry.wrap).sum = 5 ∧ (more.map Entry.pairedCount).sum = 0 ∧
    (more.all fun r => decide (r.c.delay ≤ 4957)) = true :=
  by decide +kernel

/-- Reuse the earlier spelling check. Each additional word only needs to
be checked against the previous list and its own batch. -/
theorem unique_append {xs ys : List Entry} (a : unique xs) (b : unique ys)
    (fresh : (xs.map fun r => r.c.spelling).all
      (fun x => !(ys.map fun r => r.c.spelling).contains x) = true) :
    unique (xs ++ ys) := by
  rw [unique,List.map_append,List.nodup_append]
  refine ⟨a,b,?_⟩
  rintro x hx y hy rfl
  have no := List.all_eq_true.mp fresh x hx
  simp [hy] at no

theorem combined : unique sample ∧
    count sample = ⟨344,80143345,452006,7099,7252,230,72,178,195,18⟩ ∧
    sample.countP Entry.contains = 210 ∧
    sample.countP Entry.extra = 62 ∧ (sample.map fun r => r.c.delay).sum = 108806 ∧
    (sample.map Entry.wrap).sum = 134 ∧ (sample.map Entry.pairedCount).sum = 19 ∧
    (sample.countP fun r => 0 < r.pairedCount) = 17 := by
  refine ⟨?_,by decide +kernel⟩
  exact unique_append ShortMillion.combined.1 (by decide +kernel) (by decide +kernel)

/-- Maximum delay in these 17 rows. -/
theorem longest (s : Nat) :
    (∃ q v, Good LLLRRRLLRRRLRRR.band.word s q v) ↔ 1246402 ≤ s :=
  LLLRRRLLRRRLRRR.proved.any_rectangle s

def records := block1 ++ block2 ++ block3 ++ (block4 ++ block5 ++ block6)

theorem recorded : more = records.map liftRecord := by
  simp only [more,first9,later,records,List.map_append]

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
  · exact ShortMillion.decomposition old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

theorem included (mem : r ∈ sample) : Short16.Included r := by
  rcases List.mem_append.mp mem with old | added
  · exact ShortMillion.included old
  exact Or.inr (stable added)

end AtlasFrontier.Short1300
