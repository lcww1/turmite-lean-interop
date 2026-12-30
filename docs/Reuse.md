# Reusing a result

Use Lean 4.37.1 and the [Lake dependency](../README.md#import-from-another-project). Commit the resulting manifest so a reader can identify the dependency revision. The default import needs neither Mathlib nor the Atlas certificates. Use the [API guide](Guide.md) for the full list of imports.

| What you already have | What to use | What the proof needs |
|---|---|---|
| A cyclic word and a machine | [run_eq and run_decode](../TurmiteInterop/Bridge.lean) | Matching alphabet length. Word phases must be valid. Tape support may be infinite. |
| A translating path or an observed highway | [fixed_period_iff and least_period_iff](../TurmiteInterop/Bridge.lean) | Valid start and finite initial paint. The fixed-lag statement needs a positive lag and nonzero drift. First times can differ. |
| An exclusion of positional highways | [sublinear_of_no_highway](../TurmiteInterop/Speed.lean) and [a record bound](../examples/RecordRadius.lean) | Valid start and finite paint. A timeout cannot discharge the exclusion. |
| A realised translating path | [Itinerary.classify](../TurmiteInterop/Classification.lean) | A valid word start and a positional highway. Alternatives quantify over all compatible tapes, including infinite ones. |
| A period block and drift | [Plan.visit_count](../TurmiteInterop/VisitCount.lean) and [Grouped.sound](../TurmiteInterop/GroupedVisits.lean) | Check the plan and input hypotheses. Count along the full displacement. |
| A moving checkpoint | [ReplayCut.cut](../TurmiteInterop/ReplayCut.lean) | Import TurmiteInterop.ReplayCut explicitly. Supply a verified segment, enough phase bits and a cut within the segment. |

## Try the two consumers

[Client.lean](../examples/Client.lean) supplies a painted start, transfers a lag and transfers leastness back. [RecordRadius.lean](../examples/RecordRadius.lean) derives a bound on the entire walk through T from the pointwise speed theorem. For any fixed natural C, eventually C times the largest absolute coordinate seen so far is at most T. This example uses the McNamara–Boersma result through the bridge. It makes no claim about an individual rule or a logarithmic rate.

From the library root, run

```sh
lake build TurmiteInterop
lake lean examples/Client.lean
lake lean examples/RecordRadius.lean
```

The [verifier](Verification.md) also builds both in a separate Lake project. The six isolated comparator targets cover the bridge and speed results. The classification, examples and replay utilities have their own Lean checks.

## Migrating from the combined research tree

For v0.1.0 consumers the bridge remains available through the same import. Users of the intervening research branch who relied on replay declarations from the root should add the [individual replay imports](Guide.md) or import TurmiteInterop.Replay. The [combined source at 9448eaf](https://github.com/lcww1/turmite-lean-interop/tree/9448eafb57d38931935fcdfda8c808ab33971f3e/studies/atlas-cohort) preserves the historical Atlas paths. The [Atlas companion](https://github.com/lcww1/turmite-atlas-proofs) uses its own pinned copy of the library as a dependency.

For a report, name the declaration, revision, literal rule, phase convention, initial field and pose, and what repeats. Distinguish the position, incoming heading, pre-write phase and rectangle certificate. Separate a proof of reaching a state from a continuation theorem about a supplied state. [Four worked cases](../studies/onsets/) illustrate the difference.
