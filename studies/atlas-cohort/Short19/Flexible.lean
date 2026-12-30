import Short19.Rows
import Short18.Flexible

/-! The 234 paths selected by replay length. For these nineteen additions,
a changing last slide accounts for the full deficit in the run bound. -/
namespace AtlasFrontier.Short19
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
open Short62 (Record)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def sample := Short18.sample ++ more

theorem census : count more = ⟨19,3949099,11778,315,323,16,7,9,11,0⟩ ∧
    more.countP Entry.extra = 1 ∧ (more.map fun r => r.c.delay).sum = 1447 ∧
    (more.map Entry.wrap).sum = 8 ∧ (more.map Entry.pairedCount).sum = 0 ∧
    (more.all fun r => decide (r.c.delay ≤ 561 ∧ r.c.delay < r.c.lag)) = true :=
  by decide +kernel

theorem combined : unique sample ∧
    count sample = ⟨234,12459566,178314,4049,4158,156,51,120,128,14⟩ ∧
    sample.countP Entry.contains = 141 ∧
    sample.countP Entry.extra = 42 ∧ (sample.map fun r => r.c.delay).sum = 56289 ∧
    (sample.map Entry.wrap).sum = 93 ∧ (sample.map Entry.pairedCount).sum = 16 ∧
    (sample.countP fun r => 0 < r.pairedCount) = 14 :=
  by decide +kernel

theorem longest (s : Nat) :
    (∃ q v, Good LRLRLRRLLLRLRRL.band.word s q v) ↔ 187732 ≤ s :=
  LRLRLRRLLLRLRRL.proved.any_rectangle s

def records := block1 ++ block2 ++ block3 ++ (block4 ++ block5 ++ block6)

theorem recorded : more = records.map liftRecord := by
  simp only [more,first10,later,records,List.map_append]

theorem regular : (records.all fun u =>
    decide (Short38.candidate u = false ∧ u.c.boxes + Short38.wrap u = u.c.cap)) = true :=
  by decide +kernel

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
  obtain ⟨ok,full⟩ := of_decide_eq_true (List.all_eq_true.mp regular u m)
  have last := Short38.routine ok f h
  exact ⟨last,Short18.no_pairs (u:=u) h last full⟩

theorem decomposition (mem : r ∈ sample) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · exact Short18.decomposition old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

theorem included (mem : r ∈ sample) : Short16.Included r := by
  rcases List.mem_append.mp mem with old | added
  · exact Short18.included old
  exact Or.inr (stable added)

end AtlasFrontier.Short19
