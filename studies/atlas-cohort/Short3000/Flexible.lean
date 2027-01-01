import Short3000.Rows
import Short18.Flexible

/-! Every walk in this group has uninterrupted access to its least
lag after the first success. None has a simultaneous two-edge change. -/
namespace AtlasFrontier.Short3000
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open Short16 (Entry liftRecord)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def records := (block1 ++ block2 ++ block3) ++ (block4 ++ block5 ++ block6)

theorem recorded : more = records.map liftRecord := by
  simp only [more,first7,later,records,List.map_append]

theorem ordinary : (records.all fun u =>
    decide (Short38.candidate u = false ∧ u.c.boxes + Short38.wrap u = u.c.cap)) = true :=
  by decide +kernel

variable {r : Entry} {f : Nat → Panel}

theorem passing (mem : r ∈ more) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S := by
  rw [recorded] at mem
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
  exact u.exact S

theorem counted (mem : r ∈ more) (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = r.wrap ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.pairedCount ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = r.pairedCount := by
  rw [recorded] at mem
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨routine,cap⟩ := of_decide_eq_true (List.all_eq_true.mp ordinary u m)
  have last := Short38.routine routine f h
  obtain ⟨b,c,_⟩ := Short18.no_pairs (u:=u) h last cap
  exact ⟨last,b,c⟩

theorem no_pairs (mem : r ∈ more) (h : r.Windows f) (i : Nat) (lt : i < r.c.lag) :
    ¬ joint r.c.word r.c.lag (r.c.obs+i) (f i) (f (i+1)) = 1 := by
  rw [recorded] at mem
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨routine,cap⟩ := of_decide_eq_true (List.all_eq_true.mp ordinary u m)
  exact (Short18.no_pairs (u:=u) h (Short38.routine routine f h) cap).2.2 i lt

theorem not_last (mem : r ∈ more) (h : r.Windows f) :
    ¬ joint r.c.word r.c.lag (r.c.obs+(r.c.lag-1)) (f (r.c.lag-1)) (f r.c.lag) = 1 := by
  have := r.positive
  have n := no_pairs mem h (r.c.lag-1) (by omega)
  rwa [show r.c.lag-1+1=r.c.lag by omega] at n

theorem longest (S : Nat) :
    (∃ q v, Good LRRLLRLRLLLLLLRL.band.word S q v) ↔ 2850603 ≤ S :=
  LRRLLRLRLLLLLLRL.proved.any_rectangle S

end AtlasFrontier.Short3000
