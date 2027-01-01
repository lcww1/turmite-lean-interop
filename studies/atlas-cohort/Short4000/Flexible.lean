import Short4000.Rows
import Short4000.Slides
import Short18.Flexible

/-! All eight walks have uninterrupted access to the least lag from
first success. All three paired slides occur on one walk. -/
namespace AtlasFrontier.Short4000
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def records := (block1 ++ block2 ++ block3) ++ (block4 ++ block5 ++ block6)

theorem recorded : more = records.map liftRecord := by
  simp only [more,first3,later,records,List.map_append]

def suspect (u : Short62.Record) :=
  Short38.candidate u || u.c.boxes + Short38.wrap u != u.c.cap

theorem exception : records.filter suspect = [LLRRLLRRRLRLL.result] := by rfl

variable {r : Entry} {f : Nat → Panel}

theorem passing (mem : r ∈ more) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S := by
  rw [recorded] at mem
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
  exact u.exact S

theorem accounting (mem : r ∈ more) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount ∧
    ∀ j, j < r.c.lag →
      (joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1 ↔
        r = liftRecord LLRRLLRRRLRLL.result ∧ j ∈ LLRRLLRRRLRLL.offsets) := by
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
    refine ⟨last,b,c,fun j hj => iff_of_false (no j hj) ?_⟩
    rintro ⟨eq,_⟩
    rw [eq] at zero
    exact (by decide : (liftRecord LLRRLLRRRLRLL.result).pairedCount ≠ 0) zero
  | true =>
    have found := List.mem_filter.mpr ⟨m,test⟩
    simp only [exception,List.mem_singleton] at found
    subst u
    obtain ⟨a,b,c,d⟩ := LLRRLLRRRLRLL.slides h
    exact ⟨a,b,c,fun j lt => (d j lt).trans (and_iff_right rfl).symm⟩

theorem counted (mem : r ∈ more) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount := by
  obtain ⟨a,b,c,_⟩ := accounting mem h
  exact ⟨a,b,c⟩

theorem not_last (mem : r ∈ more) (h : r.Windows f) :
    ¬ joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 := by
  have := r.positive
  intro pair
  obtain ⟨rfl,idx⟩ := ((accounting mem h).2.2.2 (r.c.lag-1) (by omega)).mp
    (by rwa [show r.c.lag-1+1=r.c.lag by omega])
  exact (by decide : 386-1 ∉ LLRRLLRRRLRLL.offsets) idx

theorem longest (S : Nat) :
    (∃ q v, Good LLRRRLRLRLLRLRLL.band.word S q v) ↔ 3595554 ≤ S :=
  LLRRRLRLRLLRLRLL.proved.any_rectangle S

end AtlasFrontier.Short4000
