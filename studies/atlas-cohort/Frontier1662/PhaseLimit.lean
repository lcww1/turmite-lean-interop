import Frontier1296.Threshold

/-! How many consecutive visits can a different starting phase mimic?
A bounded search proposes a first mismatch. Two adjacent tests certify its
meaning for every visit count, including counts longer than the word. -/
namespace AtlasFrontier.Short.Through1662
open TurmiteInterop TurmiteInterop.Itinerary
open Through1296 (offsets offsets_iff fewer_visits)
set_option autoImplicit false

def phaseLimit (w : Word) (a : Nat) : Nat :=
  ((List.range w.turns.length).takeWhile fun j =>
    decide (letter w ((a+j) % w.turns.length) = letter w j)).length

/-- A shift that preserves the entire word cannot pass this finite check. -/
def sharp (w : Word) (a k : Nat) : Bool :=
  decide (a ∈ offsets w k ∧ a ∉ offsets w (k+1))

theorem sharp_iff {w : Word} {a k : Nat} (h : sharp w a k = true) (m : Nat) :
    a ∈ offsets w m ↔ m ≤ k := by
  obtain ⟨yes,no⟩ := of_decide_eq_true h
  constructor
  · intro hm
    exact Nat.le_of_not_gt fun hn => no (fewer_visits hn hm)
  · intro le
    exact fewer_visits le yes

theorem agrees_iff {w : Word} {a k : Nat} (h : sharp w a k = true) (m : Nat) :
    Agrees w m a ↔ m ≤ k := by
  obtain ⟨pos,lt,_⟩ := offsets_iff.mp ((sharp_iff h k).mpr (Nat.le_refl _))
  rw [← sharp_iff h m,offsets_iff]
  exact ⟨fun e => ⟨pos,lt,e⟩,fun e => e.2.2⟩

end AtlasFrontier.Short.Through1662
