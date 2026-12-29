module

public import TurmiteInterop.CheckpointCost

/-! Counting payloads in a successful replay. A deletion carries a zero
value and costs one write. Keys, poses and shared definitions have no
separate price in this model. -/

@[expose] public section
namespace TurmiteInterop.CheckpointReplay
open SparseReplay
set_option autoImplicit false

def supplied : List Checkpoint → Nat
  | [] => 0
  | .full b :: cs => b.board.occupied + supplied cs
  | .patch p :: cs => p.writes.length + supplied cs

variable {f : Replay.Frame} {w : Word} {a : Snapshot} {stride : Nat}
  {cs : List Checkpoint}

theorem supplied_eq (ha : a.board.Pruned) (ok : chain f w a stride cs = true) :
    supplied cs = charge (prices a cs) (layout cs) := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    rw [chain,Bool.and_eq_true_iff] at ok
    obtain ⟨h,rest⟩ := ok
    cases c with
    | full b =>
      change MovingReplay.check f w a stride b = true at h
      unfold MovingReplay.check at h
      have hb := SparseReplay.run_pruned ha
        ((MovingReplay.run_eq f w stride a).symm.trans (of_decide_eq_true h))
      exact congrArg (b.board.occupied + ·) (ih hb rest)
    | patch p =>
      change PatchReplay.check f w a stride p = true at h
      have valid := (PatchReplay.check_iff.mp h).1
      have d := PatchReplay.diff_apply ha valid
      have tail := ih (PatchReplay.apply_pruned ha p) rest
      simp only [supplied,prices,nextState,d,layout,List.map_cons,charge,List.zipWith_cons_cons,
        List.sum_cons] at tail ⊢
      rw [tail]
      rfl

theorem length_prices (a : Snapshot) (cs : List Checkpoint) :
    (prices a cs).length = cs.length := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => simp [prices,ih]

/-- Compare the actual payload count with every legal placement on the same walk. -/
theorem minimum_supplied (ha : a.board.Pruned) (ok : chain f w a stride cs = true)
    (best : optimal (prices a cs) (layout cs) = true)
    {ys : List Bool} (legal : Legal ys) (len : ys.length = cs.length) :
    supplied cs ≤ charge (prices a cs) ys ∧
    (supplied cs = charge (prices a cs) ys → patches (layout cs) ≤ patches ys) := by
  rw [supplied_eq ha ok]
  exact (optimal_sound best).2 ys legal (len.trans (length_prices a cs).symm)

theorem run_of_check {c : Checkpoint} (h : check f w a stride c = true) :
    MovingReplay.run f w stride a = some (nextState a c) := by
  cases c with
  | full b => exact of_decide_eq_true (show decide (MovingReplay.run f w stride a = some b) = true from h)
  | patch p => exact (PatchReplay.check_iff.mp h).2

/-- Deterministic replay fixes the states, hence both prices at every boundary. -/
theorem same_prices {ds : List Checkpoint} (ok : chain f w a stride cs = true)
    (other : chain f w a stride ds = true) (len : ds.length = cs.length) :
    prices a ds = prices a cs ∧ finish a ds = finish a cs := by
  induction cs generalizing a ds with
  | nil => simp only [List.length_nil,List.length_eq_zero_iff] at len; subst ds; exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      simp only [chain,Bool.and_eq_true] at ok other
      have eq := Option.some.inj ((run_of_check other.1).symm.trans (run_of_check ok.1))
      have h := ih ok.2 (ds := ds) (eq ▸ other.2) (Nat.succ.inj len)
      simp only [prices,finish,eq,h.1,h.2,and_self]

/-- An actual minimum against all other successful legal encodings of equal length. -/
theorem best_chain (ha : a.board.Pruned) (ok : chain f w a stride cs = true)
    (best : optimal (prices a cs) (layout cs) = true)
    {ds : List Checkpoint} (other : chain f w a stride ds = true)
    (legal : Legal (layout ds)) (len : ds.length = cs.length) :
    supplied cs ≤ supplied ds ∧
    (supplied cs = supplied ds → patches (layout cs) ≤ patches (layout ds)) := by
  rw [supplied_eq ha other,(same_prices ok other len).1]
  exact minimum_supplied ha ok best legal (by simpa [layout] using len)

/-- Every alternative layout of the same length can actually be checked. -/
theorem realize (ha : a.board.Pruned) (ok : chain f w a stride cs = true)
    (ys : List Bool) (len : ys.length = cs.length) :
    ∃ ds, layout ds = ys ∧ chain f w a stride ds = true := by
  induction cs generalizing a ys with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at len
    exact ⟨[],len.symm,rfl⟩
  | cons c cs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      rw [chain,Bool.and_eq_true_iff] at ok
      have step := run_of_check ok.1
      have hb := run_pruned ha ((MovingReplay.run_eq f w stride a).symm.trans step)
      obtain ⟨ds,eq,h⟩ := ih hb ok.2 ys (Nat.succ.inj len)
      cases y with
      | false =>
        refine ⟨.patch (PatchReplay.diff a (nextState a c)) :: ds,congrArg (false :: ·) eq,?_⟩
        rw [chain,Bool.and_eq_true_iff]
        exact ⟨PatchReplay.check_diff_of_run ha step,by rwa [nextState,PatchReplay.apply_diff ha hb]⟩
      | true =>
        refine ⟨.full (nextState a c) :: ds,congrArg (true :: ·) eq,?_⟩
        rw [chain,Bool.and_eq_true_iff]
        exact ⟨decide_eq_true step,h⟩

end TurmiteInterop.CheckpointReplay
