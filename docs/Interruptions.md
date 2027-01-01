# Interruptions of a time-dependent test

Fix a test `P : Nat → Prop`. An interruption at start *s* means the test passes at an earlier start, fails at *s*, and passes again later. Keep the parameters of the test fixed. For a translating rectangle keep both lag and displacement fixed. A failure during the initial wait has no preceding pass.

Import just [TurmiteInterop.Interruptions](../TurmiteInterop/Interruptions.lean). It depends only on Lean's Init. This example proves the interruption times from a schedule whose two intervals overlap.

```lean
import TurmiteInterop.Interruptions

open TurmiteInterop TurmiteInterop.Interruptions

def gaps : Intervals := [(5,8),(7,9)]
def works (s : Nat) := 103 ≤ s ∧ contains gaps (s-100) = false

example (s : Nat) : Interrupted works s ↔ 105 ≤ s ∧ s < 109 := by
  rw [of_schedule (P:=works) (T:=100) (first:=3) (stop:=9)
      (xs:=gaps) (by decide) (fun _ => Iff.rfl)]
  simp [contains, gaps]
  omega
```

To apply `of_schedule` to another predicate, supply a reference time *T*, a first passing offset, a final passing offset and half-open intervals of failure. Prove two things.

1. `valid first stop xs = true`. Every interval begins strictly after the first pass, has positive length and ends by the final offset. The list may be unsorted.
2. For every start *t*, the actual test passes exactly when `T + first ≤ t` and `contains xs (t-T) = false`. This equivalence supplies the hard part of a dynamics application.

The conclusion includes `T ≤ s` explicitly because subtraction of natural numbers saturates at zero. With several tests, use `active rows candidates i` to filter the tests at an offset. Overlapping intervals never double-count a candidate. Supply a duplicate-free list for `at_most`. To obtain a global maximum, separately prove that no omitted test can be interrupted.

The [unit test](../Tests/Interruptions.lean) includes a later one-step failure. The [worked study](../studies/atlas-cohort/FIVE.md) reduces infinitely many possible lag and drift pairs to eight candidates before counting the maximum.
