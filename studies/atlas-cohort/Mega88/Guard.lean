import TurmiteInterop.MovingReplay

/-! Check a second departure bound while replaying in a tile-aligned frame.
The observation window and the storage frame may have different origins and
neither has to contain the other. Neither constrains the final landing. -/
namespace AtlasFrontier.Mega88
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

/-- The write window used at the terminal entrance test. -/
def window88 : Replay.Frame := ⟨-317,-275,595,557,4⟩

structure Guarded (g f : Replay.Frame) (w : Word) (a b : Snapshot) (n : Nat) : Prop where
  segment : Segment f w a b n
  inside : ∀ i, i < n → g.Inside (pos w (decode f a) i)

namespace Guarded
open MovingReplay
variable {g f : Replay.Frame} {w : Word} {a b c : Snapshot} {m n : Nat}

private theorem join (word : Word) (s : State) (u v : Nat) :
    walk word (walk word s u) v = walk word s (u+v) := by
  induction v with
  | zero => rfl
  | succ v ih => exact congrArg (step word) ih

theorem append (x : Guarded g f w a b m) (y : Guarded g f w b c n) :
    Guarded g f w a c (m+n) := by
  refine ⟨x.segment.append y.segment,?_⟩
  intro i hi
  by_cases first : i < m
  · exact x.inside i first
  unfold pos
  rw [show i=m+(i-m) by omega,← join,x.segment.destination]
  exact y.inside (i-m) (by omega)

/-- Carry an independent bound across a frame transfer. Only the new encoding
of the last state and the earlier physical bound are needed. -/
theorem extend (prefixProof : Segment f w initial b m)
    (prior : ∀ i, i < m → g.Inside (pos w blank i)) (rest : Guarded g f w b c n) :
    ∀ i, i < m + n → g.Inside (pos w blank i) := by
  intro i hi
  by_cases first : i < m
  · exact prior i first
  unfold pos
  rw [show i=m+(i-m) by omega,← join,prefixProof.from_blank.1]
  exact rest.inside (i-m) (by omega)

def loop (g f : Replay.Frame) (w : Word) : Nat → Cursor → Option Snapshot
  | 0, a => some a.save
  | n+1, a =>
      if g.Inside a.cell then (MovingReplay.advance f w a).bind (loop g f w n) else none

theorem sound {cursor : Cursor} (ok : loop g f w n cursor = some b) :
    Guarded g f w cursor.save b n := by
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
        have first : Guarded g f w cursor.save next.save 1 := by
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

def check (g f : Replay.Frame) (w : Word) (a : Snapshot) (n : Nat) (b : Snapshot) : Bool :=
  decide (loop g f w n (Cursor.start a) = some b)

theorem certify (ok : check g f w a n b = true) : Guarded g f w a b n :=
  sound (cursor := Cursor.start a) (of_decide_eq_true ok)

end Guarded
end AtlasFrontier.Mega88
