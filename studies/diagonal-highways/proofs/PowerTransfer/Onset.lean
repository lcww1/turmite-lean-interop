module

public import PowerTransfer.Eighteen
public import PowerTransfer.Trace
@[expose] public section

/-!
One phase-3 site can postpone 18-step trace repetition without changing the path.
The final visit to (2−q,−1−q) occurs at 55+18q. Its differing read obstructs
the proposed translation exactly there. All later departures agree with blank.
-/
set_option autoImplicit false
namespace PowerTransfer.Eighteen
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Memory
open TurmiteLean.Highways.Short

def site (q : Nat) : Cell := (2 - (q : Int), -1 - (q : Int))

def marked (q : Nat) : State := ⟨(0,0), .north, fun z => if z = site q then 3 else 0⟩

theorem marked_painted (q : Nat) : Painted (marked q) := by
  refine ⟨[site q], fun z hz => ?_⟩
  simp only [List.mem_singleton] at hz
  exact ite_eq_right hz

theorem marked_compatible (q : Nat) : Compatible (marked q) := by
  refine ⟨rfl,rfl,fun z => ?_⟩
  simp only [marked]
  split <;> rfl

section
variable {k : Nat} {hk : 0 < k}

theorem marked_valid (hk2 : 2 ≤ k) (q : Nat) : Valid (rule k hk) (marked q) := by
  intro z
  change (if z = site q then 3 else 0) < (blocks root k).length
  rw [length_blocks, show root.turns.length = 3 from rfl]
  split <;> omega

theorem marked_path (hk2 : 2 ≤ k) (q : Nat) :
    pos (rule k hk) (marked q) = pos (rule k hk) blank := by
  rw [path_eq (marked_valid hk2 q) (marked_compatible q), same_path]

theorem marked_heading (hk2 : 2 ≤ k) (q t : Nat) :
    dir (rule k hk) (marked q) t = dir (rule k hk) blank t :=
  (project_walk (marked_valid hk2 q) (marked_compatible q) t).heading.trans
    (projected root k hk t).heading.symm

theorem read_agrees (hk2 : 2 ≤ k) (q t : Nat) :
    old (rule k hk) (marked q) t = old (rule k hk) blank t ↔
      pos (rule k hk) blank t ≠ site q := by
  change ink _ _ t (pos _ _ t) = ink _ _ t (pos _ _ t) ↔ _
  rw [marked_path hk2 q, ink_eq_iff (marked_valid hk2 q) (valid_blank _) (marked_path hk2 q)]
  simp [marked, show blank.symbols = (fun _ => 0) from rfl]

/-- Every power with at least two copies literally extends the certified prefix. -/
private theorem literal (m : Nat) (h : 0 < m+2) :
    rule (m+2) h = LLRLLR.rule (blocks root m) := rfl

private theorem components (xs : List Rotor) (a b : Nat)
    (e : LLRLLR.trace xs a = LLRLLR.translate 1 (LLRLLR.trace xs b)) :
    dir (LLRLLR.rule xs) blank a = dir (LLRLLR.rule xs) blank b ∧
    old (LLRLLR.rule xs) blank a = old (LLRLLR.rule xs) blank b ∧
    pos (LLRLLR.rule xs) blank a = shift (-1,-1) (pos (LLRLLR.rule xs) blank b) := by
  simp only [dir, old, pos, walk_blank]
  refine ⟨congrArg Reading.heading e, congrArg Reading.symbol e, ?_⟩
  have c := congrArg Reading.cell e
  simpa [LLRLLR.trace, State.observe, LLRLLR.translate, LLRLLR.southwest, shift,
    Int.sub_eq_add_neg] using c

theorem blank_trace (hk2 : 2 ≤ k) : traceFrom (rule k hk) blank 55 18 (-1,-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk2
  rw [literal, traceFrom_iff (valid_blank _)]
  intro t ht
  exact components _ (t+18) t ((LLRLLR.exact_trace_onset (blocks root m) 55).mpr
    (Nat.le_refl 55) t ht)

private theorem reference (hk2 : 2 ≤ k) (t : Nat) :
    pos (rule k hk) blank t = (LLRLLR.trace [] t).cell := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk2
  rw [literal, pos, walk_blank, ← LLRLLR.same_trace_from_blank (blocks root m) [] t]
  rfl

-- Two finite checks of the original trace. The infinite extension uses
-- LLRLLR.blank_highway, with its original kernel-checked reset certificate.
set_option maxRecDepth 8192 in
private theorem first_site : (LLRLLR.trace [] 55).cell = (2,-1) := by decide +kernel

set_option maxRecDepth 8192 in
private theorem top (j : Fin 18) :
    (LLRLLR.trace [] (55+j.val)).cell.2 ≤ -1 ∧
    ((LLRLLR.trace [] (55+j.val)).cell.2 = -1 → j.val = 0) := by
  revert j
  decide +kernel

theorem hit (hk2 : 2 ≤ k) (q : Nat) :
    pos (rule k hk) blank (55+18*q) = site q := by
  rw [reference hk2, ← Nat.add_zero (55+18*q), LLRLLR.blank_highway [] q 0 (by decide)]
  change LLRLLR.southwest q (LLRLLR.trace [] 55).cell = _
  rw [first_site]
  rfl

theorem last_visit (hk2 : 2 ≤ k) (q t : Nat) (ht : 55+18*q < t) :
    pos (rule k hk) blank t ≠ site q := by
  obtain ⟨n,j,hj,e⟩ : ∃ n j : Nat, j < 18 ∧ t = 55+18*n+j :=
    ⟨(t-55)/18,(t-55)%18,by omega,by omega⟩
  rw [reference hk2, e, LLRLLR.blank_highway [] n j hj]
  intro eq
  have level := congrArg Prod.snd eq
  change (LLRLLR.trace [] (55+j)).cell.2 - (n : Int) = -1 - (q : Int) at level
  have bound := top ⟨j,hj⟩
  simp only at bound
  omega

/-- For each copy count at least two, a single phase-3 mark gives a prescribed
last failure of the full machine trace at lag 18. -/
theorem exact_trace_onset (hk2 : 2 ≤ k) (q A : Nat) :
    traceFrom (rule k hk) (marked q) A 18 (-1,-1) ↔ 56 + 18*q ≤ A := by
  have base := (traceFrom_iff (valid_blank _) _ _ _).mp (blank_trace (hk := hk) hk2)
  rw [traceFrom_iff (marked_valid hk2 q)]
  constructor
  · intro tr
    apply Classical.byContradiction
    intro late
    let T := 55 + 18*q
    have bad := (tr T (by unfold T; omega)).2.1
    have good := (base T (by unfold T; omega)).2.1
    have after := (read_agrees (hk := hk) hk2 q (T+18)).mpr
      (last_visit hk2 q _ (by unfold T; omega))
    have same := bad.symm.trans (after.trans good)
    exact (read_agrees hk2 q T).mp same (hit hk2 q)
  · intro late t ht
    rw [marked_heading hk2 q, marked_heading hk2 q,
        (read_agrees (hk := hk) hk2 q (t+18)).mpr (last_visit hk2 q _ (by omega)),
        (read_agrees (hk := hk) hk2 q t).mpr (last_visit hk2 q _ (by omega)),
        marked_path hk2 q]
    exact base t (by omega)

end

/-- A concrete family with fixed path onset and least period, but no common
full-trace onset. The alphabet has 3k phases and the one marked cell has phase 3. -/
theorem single_mark (k : Nat) (hk2 : 2 ≤ k) (q : Nat) :
    let w := rule k (by omega)
    pos w (marked q) = pos w blank ∧
    (∀ A, Translates w (marked q) A 18 (-1,-1) ↔ 38 ≤ A) ∧
    TurmiteInterop.LeastLag (lags w (marked q)) 18 ∧
    (∀ A, traceFrom w (marked q) A 18 (-1,-1) ↔ 56 + 18*q ≤ A) := by
  dsimp only
  exact ⟨marked_path hk2 q, exact_path_onset (marked_valid hk2 q) (marked_compatible q),
    least_eighteen (marked_valid hk2 q) (marked_painted q) (marked_compatible q),
    exact_trace_onset hk2 q⟩

end PowerTransfer.Eighteen
