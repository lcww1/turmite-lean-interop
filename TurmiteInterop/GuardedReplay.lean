module

public import TurmiteInterop.MovingReplay

/-!
# Checking a departure restriction during sparse replay

The test is independent of the storage frame. It may, for example, exclude
an infinite quadrant. All departures must pass, including the very first
one. The final landing may be forbidden. The unmodified sparse snapshot
can be used to continue a check or to inspect a finite sample.

`Guarded.untouched` gives a tape equality off the allowed set, even for
nonblank input. The converse fails when a phase wraps around.
-/
@[expose] public section
namespace TurmiteInterop.GuardedReplay
open SparseReplay
set_option autoImplicit false

structure Guarded (allow : Cell → Bool) (f : Replay.Frame) (w : Word)
    (a b : Snapshot) (n : Nat) : Prop where
  segment : Segment f w a b n
  inside : ∀ i, i < n → allow (pos w (SparseReplay.decode f a) i) = true

variable {allow other : Cell → Bool} {f : Replay.Frame} {w : Word}
  {a b c : Snapshot} {m n : Nat}

private theorem join (word : Word) (s : State) (u v : Nat) :
    walk word (walk word s u) v = walk word s (u+v) := by
  induction v with
  | zero => rfl
  | succ v ih => exact congrArg (step word) ih

theorem Guarded.append (x : Guarded allow f w a b m) (y : Guarded allow f w b c n) :
    Guarded allow f w a c (m+n) := by
  refine ⟨x.segment.append y.segment,?_⟩
  intro i hi
  by_cases first : i < m
  · exact x.inside i first
  unfold pos
  rw [show i=m+(i-m) by omega,← join,x.segment.destination]
  exact y.inside (i-m) (by omega)

/-- No per-move guard is needed if the storage frame already excludes the region. -/
theorem of_frame (seg : Segment f w a b n)
    (safe : ∀ z, f.Inside z → allow z = true) : Guarded allow f w a b n :=
  ⟨seg,fun i hi => safe _ (seg.bounded i hi)⟩

theorem Guarded.weaken (x : Guarded allow f w a b n)
    (sub : ∀ z, f.Inside z → allow z = true → other z = true) :
    Guarded other f w a b n :=
  ⟨x.segment,fun i h => sub _ (x.segment.bounded i h) (x.inside i h)⟩

theorem Guarded.from_blank (x : Guarded allow f w initial b n) :
    walk w blank n = SparseReplay.decode f b ∧ ∀ i, i < n → allow (pos w blank i) = true := by
  simpa only [start] using And.intro x.segment.destination x.inside

theorem untouched {s : State} (ok : ∀ i, i < n → allow (pos w s i) = true)
    {z : Cell} (off : allow z = false) : (walk w s n).symbols z = s.symbols z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ne : z ≠ (walk w s n).cell := by
      intro h
      exact Bool.false_ne_true (off.symm.trans (h.symm ▸ ok n (by omega) : allow z = true))
    rw [walk,step]
    simp only [ne,ite_false,ih (fun i hi => ok i (by omega))]

theorem Guarded.untouched (x : Guarded allow f w a b n) {z : Cell} (off : allow z = false) :
    read f b.board z = read f a.board z := by
  have h := GuardedReplay.untouched x.inside off
  rw [x.segment.destination] at h
  exact h

theorem Guarded.blank_off (x : Guarded allow f w initial b n) {z : Cell}
    (off : allow z = false) : read f b.board z = 0 := by
  have h := GuardedReplay.untouched x.from_blank.2 off
  rw [x.from_blank.1] at h
  exact h

open MovingReplay

def loop (allow : Cell → Bool) (f : Replay.Frame) (w : Word) : Nat → Cursor → Option Snapshot
  | 0, a => some a.save
  | n+1, a =>
      if allow a.cell then (MovingReplay.advance f w a).bind (loop allow f w n) else none

theorem sound {cursor : Cursor} (ok : loop allow f w n cursor = some b) :
    Guarded allow f w cursor.save b n := by
  induction n generalizing cursor with
  | zero =>
    cases Option.some.inj ok
    exact ⟨⟨rfl,fun _ hi => by omega⟩,fun _ hi => by omega⟩
  | succ n ih =>
    rw [loop] at ok
    split at ok
    · rename_i inside
      cases h : MovingReplay.advance f w cursor with
      | none => simp [h] at ok
      | some next =>
        have saved : SparseReplay.advance f w cursor.save = some next.save := by
          rw [← MovingReplay.advance_eq,h]
          rfl
        obtain ⟨tileBound,eq⟩ := SparseReplay.advance_sound f saved
        have first : Guarded allow f w cursor.save next.save 1 := by
          refine ⟨⟨eq,?_⟩,?_⟩
          · intro i lt
            rw [show i=0 by omega]
            exact tileBound
          · intro i lt
            rw [show i=0 by omega]
            exact inside
        rw [Nat.add_comm]
        exact first.append (ih (by simpa [h] using ok))
    · contradiction

def check (allow : Cell → Bool) (f : Replay.Frame) (w : Word)
    (a : Snapshot) (n : Nat) (b : Snapshot) : Bool :=
  decide (loop allow f w n (Cursor.start a) = some b)

theorem certify (ok : check allow f w a n b = true) : Guarded allow f w a b n :=
  sound (cursor := Cursor.start a) (of_decide_eq_true ok)

end TurmiteInterop.GuardedReplay
