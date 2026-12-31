# How many turns does a path determine?

[Lean source](../TurmiteInterop/TurnPrefix.lean) · [A 26-move application](../studies/atlas-cohort/Sweep22/Opening.lean) · [Exact counts at extreme sites](ExtremeVisits.md)

Start two ants on blank tape at the origin facing north. Let *k* be the largest number of departures from a single cell in the first *n* moves of the first ant. Then **the positions agree through landing *n* exactly when the first *k* letters of the cyclically extended words agree**. Compare the letters at the literal starting phase. The words can have different lengths.

For example, consider the word `LLLRLLR`. In its first 26 moves the largest count is seven, attained at the origin. The [opening proof](../studies/atlas-cohort/Sweep22/Opening.lean) therefore applies to every word beginning with those seven letters, including `LLLRLLRRLLLLRRR`. In every case (0, 1) is a northwest extreme at times 15 through 25. The ant departs from it for the third time at 23. It stays extreme through two more landings, then loses that status on a landing at (−1, 1). Reaching the departure bound does not imply that a fourth visit causes the loss.

## Reuse the proof

`SamePath w u n` compares all positions at times 0 through *n* inclusive. `TurnPrefix w u k` compares letters at indices 0 through *k* − 1, with each index reduced modulo the corresponding word length.

```lean
import TurmiteInterop.TurnPrefix
open TurmiteInterop TurmiteInterop.Itinerary

example {w u : Word} {n k : Nat}
    (seen : ∃ z, rank (pos w blank) z n = k)
    (cap : ∀ i, i < n → rank (pos w blank) (pos w blank i) i < k) :
    SamePath w u n ↔ TurnPrefix w u k :=
  samePath_iff seen cap
```

The finite upper bound checks the number of **prior** departures at every departure time. Checking that this is less than *k* ensures that no site's final count exceeds *k*. For sufficiency alone use `TurnPrefix.suffices_for` with just the bound. For necessity use `SamePath.forces` with just a cell visited at least *k* times before the landing. These statements also cover *n* = 0.

## Why it works

A shared path fixes the incoming heading at every step. The next position then fixes the turn. At any site with *k* departures these successive turns must be letters 0 through *k* − 1 of both periodically extended words. Conversely, suppose the paths agree through the current departure site. Its number of earlier departures is the same in both walks. When that rank is less than *k*, the turn agreement gives the next common position. This uses the chronological visit argument [credited to Jillhewar and McNamara](../NOTICE.md).

Equal positions in this statement determine headings and counts. The pre-write symbols can already differ. The [tests](../Tests/Extreme.lean) use RRL and R. Their first eight moves agree, but on the second visit to the origin the corresponding symbols are 1 and 0. Their ninth moves differ. For transferring equality of full states via a sum of phases, see [SeedTransfer](../TurmiteInterop/SeedTransfer.lean).
