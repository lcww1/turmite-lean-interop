# How late can an ant start repeating its colours?

A Lean 4.37.1 application of [TurmiteLean Interop v0.1.0](https://github.com/lcww1/turmite-lean-interop/tree/v0.1.0) to the [TurmiteLean short-powers study](https://github.com/lcww1/turmite-lean/tree/764a3c617c38149d0c51793cbf034d2f296c6066/studies/short-powers).

**One painted cell can delay the repeating colour trace by an arbitrarily long time while leaving every move unchanged.** With infinitely many carefully chosen marks the positional highway persists and the full trace never becomes periodic up to translation.

[Worked Lean examples](Examples.lean) · [Main consequences](PowerTransfer.lean) · [Proof dependency audit](evidence/audit.txt) · [Verification](#verify)

## The diagonal criterion

The [accompanying research note](../Highways.pdf) extends the single-mark and square-index examples. [Coding.lean](PowerTransfer/Coding.lean) proves `diagonal_cut_iff`, `diagonal_spectrum` and `every_multiple`. For any set S of nonnegative integers, put phase 3 at (2 − q, −1 − q) exactly for q in S. No finite-support assumption is used. At every cut A ≥ 55, the trace translates with lag 18d and drift (−d, −d) if and only if membership agrees at q and q + d for every q with 55 + 18q ≥ A. These are all the possible positive translating lags and displacements. Choosing S to be the multiples of m realizes least observed lag 18m for any positive integer m.

## The experiment and theorem

Take the literal rule `LLRLLR`, facing north at (0, 0). At each departure read the old phase, turn, increment that cell modulo six, then advance one square. East and north are positive. At time t exactly t moves have finished.

Choose any natural number q. Paint just **(2 − q, −1 − q)** with phase **3** and leave all other cells at phase zero. Every turn in the six-phase rule equals the turn three phases later. The mark therefore cannot change any move. It can still change what the machine reads.

[Theorem single_mark](PowerTransfer/Onset.lean) proves the following for every q and, more generally, every literal power `(LLR)ᵏ` with k ≥ 2 and alphabet size 3k.

* The entire path equals the blank path. The least positive translating period of the observed machine trace is 18. The displacement at that lag is (−1, −1).
* Positions translate every 18 moves from A onwards **if and only if A ≥ 38**.
* Positions, incoming headings and full old phases translate together every 18 moves from A onwards **if and only if A ≥ 56 + 18q**.

The last comparison is of the old phase number itself, before the write. Reducing the phase modulo three would erase the effect. A translating trace imposes no translation requirement on the trail left behind.

| q | Site at phase 3 | First positional onset | Last failed trace comparison | First full-trace onset |
| ---: | --- | ---: | ---: | ---: |
| 0 | (2, −1) | 38 | 55 | 56 |
| 1 | (1, −2) | 38 | 73 | 74 |
| 10 | (−8, −11) | 38 | 235 | 236 |
| 100 | (−98, −101) | 38 | 1,855 | 1,856 |
| 1,000 | (−998, −1,001) | 38 | 18,055 | 18,056 |

The [original blank certificate](Upstream/TurmiteLean/Highways/LLRLLR.lean) gives full-trace onset 55 for the unmarked six-phase rule. Each marked site above receives its last visit at T = 55 + 18q. The read there differs from the blank read. The site visited 18 moves later is unmarked, so equality fails at T. From T + 1 on, every read agrees with the blank trajectory. Lean checks the first 18 block positions and uses the original infinite translation theorem to exclude any later visit. This establishes the first possible onset, not just an upper bound.

## Why finite paint matters

Instead, put phase 3 at every site (2 − n², −1 − n²) for n = 0, 1, 2, … . All other phases remain zero. The tape is valid. Every turn and every position still agrees with blank.

At time 55 + 18q, comparing the machine's read with the blank read detects exactly whether q is square. Any translating trace period must be 18d for a positive integer d, by the original positional divisibility theorem. Such a period would force the square indicator to repeat with lag d eventually. For a sufficiently large n, the number n² + d lies strictly between n² and (n + 1)². This is impossible.

[Theorem finite_paint_essential](PowerTransfer/Infinite.lean) proves this for every k ≥ 2. [Theorem fails_without_finite_paint](PowerTransfer.lean) gives an unconditional six-phase counterexample stated entirely in the public Interop types. This explains the finite-support hypothesis in `TurmiteInterop.highway_iff`. The result does not say that every infinite initial tape prevents repetition.

## What the library contributes

[Power.lean](Upstream/Power.lean) projects a blank repeated word onto its root. That proof alone compares positions, headings and reads **modulo** the root length. The observed machine trace uses the full alphabet, so this projection alone cannot justify equality of observed periods.

1. [Adapter](PowerTransfer/Adapter.lean) maps the actual TurmiteLean word and state types into the scoped library. It proves equality of the complete walk at every physical time. `transfer`, `periods` and `least` invoke the published `fixed_period_iff`, `period_sets` and `least_period_iff` respectively.
2. [Lifts](PowerTransfer/Lifts.lean) extends the original projection to arbitrary poses and valid initial phases of the larger word. For a finite starting tape, `observed_iff` applies the published bridge on both sides of the positional equivalence. This transfers **every** positive lag and nonzero vector, allowing different onsets. `least_iff` transfers minimality.
3. [Eighteen](PowerTransfer/Eighteen.lean) uses the original `Short.same_translation` to descend from `LLRLLR` to `LLR`. It lifts the result to all positive powers, starting north at the origin on any valid finite tape of multiples of three. The observed translating pairs are precisely (18d, (−d, −d)) for integers d ≥ 1.
4. [Trace](PowerTransfer/Trace.lean) uses the published `run_eq` and exact reads to reason about specified start times. [Onset](PowerTransfer/Onset.lean) and [Infinite](PowerTransfer/Infinite.lean) prove the sharp examples above. Exact onsets require this extra argument because `fixed_period_iff` quantifies the start times separately.

## Verify

With Git, elan and Python 3.10 or newer, run from this directory. The first build needs GitHub access for the pinned Interop package and may install the Lean toolchain. No Mathlib or Golly installation is needed for the proofs.

```sh
lake build
python3 -B scripts/verify.py
```

For a fresh kernel replay of the entire example import closure and byte-for-byte comparison of the 37 reconstructed sources with their pinned revisions on GitHub, install curl and run

```sh
python3 -B scripts/verify.py --fresh --online
```

The verifier checks the resolved Git commit, runs [Audit.lean](Audit.lean), inspects 22 direct theorem dependencies in compiled proof terms and checks 19 axiom reports against the standard set `propext`, `Classical.choice`, `Quot.sound`. The [source guide](SOURCES.md) specifies the reversible module edits. A new checkout builds its own Lean artifacts.

For a quick inspection after building, run

```sh
printf 'import PowerTransfer\n#check PowerTransfer.Eighteen.single_mark\n#print axioms PowerTransfer.fails_without_finite_paint\n' | lake env lean --stdin
```

See [sources and checks](SOURCES.md) for revisions, the separate finite Golly cross-check, attribution and limits. These are machine-checked results. No literature priority or independent human review is claimed.
