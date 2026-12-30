import Short18.Rows
import Short16.Flexible

/-! The 215 paths selected by replay length. For these eighteen additions,
a changing last slide accounts for the full deficit in the run bound. -/
namespace AtlasFrontier.Short18
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord unique count)
open Short62 (Record)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def sample := Short16.sample ++ more

theorem census : count more = ⟨18,2717988,12472,262,270,10,5,6,10,0⟩ ∧
    more.countP Entry.extra = 3 ∧ (more.map fun r => r.c.delay).sum = 1886 ∧
    (more.map Entry.wrap).sum = 8 ∧ (more.map Entry.pairedCount).sum = 0 ∧
    (more.all fun r => decide (r.c.delay ≤ 471 ∧ r.c.delay < r.c.lag)) = true :=
  by decide +kernel

theorem combined : unique sample ∧
    count sample = ⟨215,8510467,166536,3734,3835,140,44,111,117,14⟩ ∧
    sample.countP Entry.contains = 130 ∧
    sample.countP Entry.extra = 41 ∧ (sample.map fun r => r.c.delay).sum = 54842 ∧
    (sample.map Entry.wrap).sum = 85 ∧ (sample.map Entry.pairedCount).sum = 16 ∧
    (sample.countP fun r => 0 < r.pairedCount) = 14 :=
  by decide +kernel

theorem longest (s : Nat) :
    (∃ q v, Good LLLLRRRRRLLLLLR.band.word s q v) ↔ 150264 ≤ s :=
  LLLLRRRRRLLLLLR.proved.any_rectangle s

def records := block1 ++ block2 ++ block3 ++ (block4 ++ block5 ++ block6)

theorem recorded : more = records.map liftRecord := by
  simp only [more,first9,later,records,List.map_append]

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

/-- For any recorded path whose changing final slide or stationary
final slide uses the entire deficit, there can be no joint slide. -/
theorem no_pairs {u : Record} (h : Short38.Windows u f)
    (last : changed (f (u.c.lag-1)) (f u.c.lag) = Short38.wrap u)
    (full : u.c.boxes + Short38.wrap u = u.c.cap) :
    doubles u.c.word u.c.obs u.c.lag f u.c.lag = Short38.pairedCount u ∧
    doubles u.c.word u.c.obs u.c.lag f (u.c.lag-1) = Short38.pairedCount u ∧
    ∀ j, j < u.c.lag → ¬ joint u.c.word u.c.lag (u.c.obs+j) (f j) (f (j+1)) = 1 := by
  have b := h.balance
  have zero : doubles u.c.word u.c.obs u.c.lag f u.c.lag = 0 := by omega
  have small := Short25.grows (r:=u) (f:=f) (show u.c.lag-1 ≤ u.c.lag by omega)
  have clear : Short38.pairedCount u = 0 := by unfold Short38.pairedCount; omega
  rw [clear]
  exact ⟨zero,by omega,fun _ hj => Short25.no_pair (r:=u) zero hj⟩

theorem counted (mem : r ∈ more) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount ∧
    ∀ j, j < r.c.lag → ¬ joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1 := by
  rw [recorded] at mem
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ok,full⟩ := of_decide_eq_true (List.all_eq_true.mp regular u m)
  have last := Short38.routine ok f h
  exact ⟨last,no_pairs (u:=u) h last full⟩

theorem decomposition (mem : r ∈ sample) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount := by
  rcases List.mem_append.mp mem with old | added
  · exact Short16.decomposition old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

theorem included (mem : r ∈ sample) : Short16.Included r := by
  rcases List.mem_append.mp mem with old | added
  · exact Short16.included old
  exact Or.inr (stable added)

end AtlasFrontier.Short18
