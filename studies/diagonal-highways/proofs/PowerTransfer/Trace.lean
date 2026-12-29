module

public import PowerTransfer.Adapter
@[expose] public section

/-! A version of the machine observation with a *specified* start time.
We require equality of both incoming headings and the complete old phases. -/
set_option autoImplicit false
namespace PowerTransfer
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Memory

/-- The body of Interop.Observed, retaining its starting time A. -/
def traceFrom (w : Word) (s : State) (A p : Nat) (v : Cell) : Prop :=
  let run := TurmiteInterop.Steady.run (controller w) (start w s)
  ∀ t, A ≤ t →
    (run (t+p)).state = (run t).state ∧ (run (t+p)).read = (run t).read ∧
    (run (t+p)).pos = TurmiteInterop.Steady.shift (run t).pos (TurmiteInterop.point v)

theorem observed_iff_from (w : Word) (s : State) (p : Nat) (v : Cell) :
    observed w s p v ↔ ∃ A, traceFrom w s A p v := Iff.rfl

private theorem headings (a b : Side) :
    TurmiteInterop.heading (side a) = TurmiteInterop.heading (side b) ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem translated (a b v : Cell) :
    TurmiteInterop.point a =
      TurmiteInterop.Steady.shift (TurmiteInterop.point b) (TurmiteInterop.point v) ↔
      a = shift v b := by
  rw [← TurmiteInterop.point_shift]
  exact ⟨fun e => congrArg TurmiteInterop.pair e, fun e => congrArg TurmiteInterop.point e⟩

/-- Unlike a positions-only proof this equivalence preserves the exact onset. -/
theorem traceFrom_iff {w : Word} {s : State} (ok : Valid w s) (A p : Nat) (v : Cell) :
    traceFrom w s A p v ↔ ∀ t, A ≤ t →
      dir w s (t+p) = dir w s t ∧ old w s (t+p) = old w s t ∧
      pos w s (t+p) = shift v (pos w s t) := by
  unfold traceFrom
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  rw [Fin.ext_iff (a := (TurmiteInterop.Steady.run (controller w) (start w s) (t+p)).read)]
  rw [show (TurmiteInterop.Steady.run (controller w) (start w s) (t+p)).read.val =
      old w s (t+p) from machineRead_eq ok _,
      show (TurmiteInterop.Steady.run (controller w) (start w s) t).read.val =
      old w s t from machineRead_eq ok _]
  unfold controller start
  rw [TurmiteInterop.run_eq (alphabet w) (valid ok), TurmiteInterop.run_eq (alphabet w) (valid ok),
      walk_eq, walk_eq]
  exact and_congr (headings _ _) (and_congr Iff.rfl (translated _ _ _))

/-- Along two coincident paths each site's initial equality or inequality of
phases is preserved. Increment modulo the alphabet size is injective in range. -/
theorem ink_eq_iff {w : Word} {s r : State} (hs : Valid w s) (hr : Valid w r)
    (paths : pos w s = pos w r) (z : Cell) (t : Nat) :
    ink w s t z = ink w r t z ↔ s.symbols z = r.symbols z := by
  have inc : ∀ a b : Nat, a < w.turns.length → b < w.turns.length →
      ((a+1) % w.turns.length = (b+1) % w.turns.length ↔ a = b) := by
    intro a b ha hb
    by_cases A : a+1 < w.turns.length
    · rw [Nat.mod_eq_of_lt A]
      by_cases B : b+1 < w.turns.length
      · rw [Nat.mod_eq_of_lt B]; omega
      · rw [show b+1 = w.turns.length by omega, Nat.mod_self]; omega
    · rw [show a+1 = w.turns.length by omega, Nat.mod_self]
      by_cases B : b+1 < w.turns.length
      · rw [Nat.mod_eq_of_lt B]; omega
      · rw [show b+1 = w.turns.length by omega, Nat.mod_self]; omega
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [next_ink, next_ink, paths]
    split
    next hit =>
      rw [inc _ _ (read_valid hs t) (read_valid hr t)]
      change ink w s t (pos w s t) = ink w r t (pos w r t) ↔ _
      rw [paths, ← hit]
      exact ih
    next => exact ih

end PowerTransfer
