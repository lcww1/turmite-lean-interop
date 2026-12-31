import Sweep48.Positions

/-! Finite difference table. This file uses only the proposed formula
for the sites. Interval.lean checks it against the actual walk. -/
namespace AtlasFrontier.SwitchGuard.Gap48
open TurmiteInterop
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

structure Change where
  time : Nat
  eastward : Bool
  northward : Bool
  added : Cell
  lost : List Cell
  deriving DecidableEq

def log : List Change := [
  ⟨50352143,true,false,(484,223),[(483,223)]⟩,
  ⟨51667423,false,true,(-290,581),[]⟩,
  ⟨52330092,true,false,(488,294),[]⟩,
  ⟨52330093,true,false,(489,294),[(488,294)]⟩,
  ⟨52330112,true,false,(490,294),[(489,294)]⟩,
  ⟨52330113,true,false,(491,294),[(490,294)]⟩,
  ⟨52330116,true,false,(492,294),[(491,294)]⟩,
  ⟨52330117,true,false,(493,294),[(492,294)]⟩,
  ⟨52330136,true,false,(494,294),[(493,294)]⟩,
  ⟨52330137,true,false,(495,294),[(494,294)]⟩]

def changes (t : Nat) (sx sy : Bool) :=
  log.filter fun e => decide (e.time = t ∧ e.eastward = sx ∧ e.northward = sy)

def diff (a b : List Cell) := a.filter (fun z => decide (z ∉ b))

def matchesAt (t : Nat) (sx sy : Bool) : Prop :=
  diff (sites t sx sy) (sites (t-1) sx sy) = (changes t sx sy).map Change.added ∧
  diff (sites (t-1) sx sy) (sites t sx sy) = (changes t sx sy).flatMap Change.lost

instance (t : Nat) (sx sy : Bool) : Decidable (matchesAt t sx sy) := by
  unfold matchesAt
  infer_instance

theorem totals :
    log.length = 10 ∧ (log.map Change.time).Nodup ∧
    (log.all fun e => decide (50352142 < e.time ∧ e.time < 52330140)) = true ∧
    (log.flatMap Change.lost).length = 8 ∧
    (log.filter fun e => e.lost.isEmpty).map Change.time = [51667423,52330092] ∧
    (log.filter fun e => !e.lost.isEmpty).all (fun e =>
      e.eastward && !e.northward && e.lost == [(e.added.1-1,e.added.2)]) = true :=
  by decide +kernel

private theorem table (sx sy : Bool) :
    (log.all fun e => decide (matchesAt e.time sx sy)) = true := by
  cases sx <;> cases sy <;> decide +kernel

private theorem same (t : Nat) (lo : 50352142 < t) (skip : t ∉ log.map Change.time) :
    sites t = sites (t-1) := by
  simp only [log,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
    or_false,not_or] at skip
  have h (k : Nat) (ne : t ≠ k) : (t-1 < k) ↔ t < k := by omega
  funext sx sy
  cases sx <;> cases sy <;> simp only [sites,west,east,tip,
    show t ≠ 50352142 by omega,show t-1 ≠ 50352142 by omega,
    h 51667423 (by omega),h 52330092 (by omega),h 52330093 (by omega),
    h 52330112 (by omega),h 52330113 (by omega),h 52330116 (by omega),
    h 52330117 (by omega),h 52330136 (by omega),h 52330137 (by omega)]

theorem difference (t : Nat) (lo : 50352142 < t) (sx sy : Bool) : matchesAt t sx sy := by
  by_cases event : t ∈ log.map Change.time
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp event
    exact of_decide_eq_true (List.all_eq_true.mp (table sx sy) _ he)
  · have no : changes t sx sy = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      have m := List.mem_filter.mp he
      exact event (List.mem_map.mpr ⟨e,m.1,(of_decide_eq_true m.2).1⟩)
    have self (a : List Cell) : diff a a = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      simp [diff]
    unfold matchesAt
    rw [no,same t lo event,self]
    exact ⟨rfl,rfl⟩

end AtlasFrontier.SwitchGuard.Gap48
