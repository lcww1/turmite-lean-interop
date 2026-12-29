# Primitive LLR and the fixed-path classification

[Research note](Note.md) · [Reusable Lean API](../../docs/Classification.md) · [Survey](survey/) · [Review](REVIEW.md) · [Progress](PROGRESS.md)

The blank `LLR` path has least positional lag 18 from move 38. On exactly that path, one can realise any positive multiple of 18 as the least observational lag, or preclude every observational highway. This works with a primitive three-phase word. The larger least lags and absence of a highway require infinite paint. A single marked cell can delay the onset arbitrarily while retaining lag 18.

## Proof map

| Statement | Source and declarations |
| --- | --- |
| No nontrivial rotation of LLR, exact geometric cut, positions and all single visits | [Geometry](Primitive/Geometry.lean) · `primitive`, `path_cut`, `positions`, `visits`, `unique` |
| Necessary and sufficient restrictions on **every** valid tape at the prescribed pose | [Visits](Primitive/Visits.lean) · `Admissible`, `classify`, `ray_read` |
| Every cut for every possible positive lag, including the comparison from move 51 | [Cuts](Primitive/Cuts.lean) · `digit_read`, `cut_iff` |
| All lag and drift pairs in the machine model | [Spectrum](Primitive/Spectrum.lean) · `spectrum`, `position_class`, `mark_spectrum` |
| Sharp delays, all least multiples and absence of a highway | [Spectrum](Primitive/Spectrum.lean) · `blank_cut`, `single_mark`, `every_multiple`, `multiple_cut`, `squares`, `counterexample` |
| Applying the general theorem to LLR, LR and RL | [Primitive](Primitive.lean) · `minimum`, `flexible`, `via_general`, `Primitive.Binary.rigid` |

Study declarations are in `Primitive.LLR` unless otherwise indicated. The generic results live in `TurmiteInterop.Itinerary`. The root library has no dependency on the study.

## Verification

From the repository root, with Lean 4.37.1, Lake and Python 3.10 or later, run

```sh
python3 -B studies/primitive-highways/verify.py
```

The script checks the survey totals, builds the development and compiles the [client example](../../docs/Classification.md). It runs the Lean rotation test on the derived CSV, checks 50 named declarations for nonstandard axioms, then runs `leanchecker --fresh` on the entire import closure. See [verify.py](verify.py) for the audited names. The permitted set consists of `propext`, `Classical.choice` and `Quot.sound`. Finite walk certificates use kernel reduction. The [Atlas calculation](survey/) has a separate reproduction command. Its measured visit counts do not appear as hypotheses in the primitive LLR proofs.

The [Lake manifest](lake-manifest.json) uses two local path dependencies. The top-level dependency selects this checkout's library even when reusing the old study as a library. Running the earlier project on its own still uses its published v0.1.0 pin. The [older source guide](../diagonal-highways/proofs/SOURCES.md) documents its 37 upstream files, visibility adaptations and source checks. The new proof projects the certified six-phase blank run to LLR, checks the earlier cut and proves a new classification at the literal three-phase alphabet.

## Credit

The [note](Note.md#5-relation-to-prior-work) traces the classical criteria of Atharva Jillhewar and Hao Ke and credits Tim McNamara’s [multicolour rank and exception argument](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659). The [earlier seed checker](https://github.com/lcww1/turmite-lean/blob/3f87fc8d87abc4e61f92ad000ad06677f0f7da45/TurmiteLean/Highways/FiniteSeedExamples.lean) tested a finite edit at the first of these sites for LLRLLR. The previous [diagonal study](../diagonal-highways/) changed phase by three on a different ray. See [NOTICE](../../NOTICE.md) for the model and contributor credits.
