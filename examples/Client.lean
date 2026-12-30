module

public import TurmiteInterop.Seeds

/-! This file also builds in a separate Lake project depending only on the library. -/
@[expose] public section
namespace Client
open TurmiteInterop

def rl : Word := ⟨[.right, .left], by decide⟩
def start := seed rl (3,-5) .south [((3,-5), ⟨1, by decide⟩)]

-- The painted seed in the finite-seed packet, before and after one move.
example : start = seed rl (3,-5) (side 2) [((3,-5), ⟨1, by decide⟩)] ∧
    old rl start 0 = 1 ∧ pos rl start 1 = (4,-5) ∧ heading (dir rl start 1) = 1 ∧
    ink rl start 1 (3,-5) = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A later observation tail and all intervening position comparisons suffice. -/
example {T A p : Nat} {v : Cell} (tail : Repeats rl start A p v)
    (prefixCheck : ∀ t, T ≤ t → t < A → pos rl start (t+p) = shift v (pos rl start t)) :
    Translates rl start T p v := by
  intro t ht
  by_cases h : t < A
  · exact prefixCheck t ht h
  · exact (tail t (Nat.le_of_not_lt h)).1

/-- A proof about the positional trace suffices for the machine's richer trace. -/
theorem transfer {p : Nat} {v : Cell} (hp : 0 < p) (hv : v ≠ (0,0))
    (h : ∃ N, Translates rl start N p v) :
    Observed (machine rl 1) (encode start 1) p (point v) :=
  (fixed_period_iff rfl valid_seed painted_seed hp hv).mp h

/-- A result proved on the finite-control side can travel the other way. -/
theorem back {p : Nat} (h : LeastLag (ObsPeriod (machine rl 1) (encode start 1)) p) :
    LeastLag (PosPeriod rl start) p :=
  (least_period_iff rfl valid_seed painted_seed p).mpr h

end Client
