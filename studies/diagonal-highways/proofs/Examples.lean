module

public import PowerTransfer
@[expose] public section

/-! A small consumer. No finite orbit replay or classical decision oracle is used. -/
namespace Examples
open PowerTransfer PowerTransfer.Eighteen
open TurmiteLean.Highways.Memory

abbrev six := rule 2 (by decide)
abbrev s := marked 1000

example : site 1000 = (-998, -1001) := rfl
example : s.symbols (-998,-1001) = 3 := rfl

/-- Translate one cell west and one south every 18 moves, from move 38. -/
theorem position_start : Translates six s 38 18 (-1,-1) :=
  ((single_mark 2 (by decide) 1000).2.1 38).mpr (by decide)

/-- At the preceding move the full machine observation still fails. -/
theorem sharp_threshold :
    ¬ traceFrom six s 18055 18 (-1,-1) ∧ traceFrom six s 18056 18 (-1,-1) := by
  have law := (single_mark 2 (by decide) 1000).2.2.2
  exact ⟨fun e => (by decide : ¬ 56 + 18*1000 ≤ 18055) ((law 18055).mp e),
    (law 18056).mpr (by decide)⟩

/-- This type uses only Interop's observed period predicate for the constructed machine. -/
theorem machine_least :
    TurmiteInterop.LeastLag (TurmiteInterop.ObsPeriod (controller six) (start six s)) 18 :=
  (single_mark 2 (by decide) 1000).2.2.1

/-- A nine-phase example. Doubling the lag doubles the drift. -/
theorem nine_phases : observed (rule 3 (by decide)) (marked 10) 36 (-2,-2) :=
  (spectrum (marked_valid (k := 3) (by decide) 10) (marked_painted 10)
    (marked_compatible 10) (by decide) (by decide)).mpr ⟨2,by decide,rfl,rfl⟩

end Examples
