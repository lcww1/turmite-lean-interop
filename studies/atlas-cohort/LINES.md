# Two interruptions on one drift line

[Examples](Split168/LineStudy.lean) · [Timing law](LastFailure/Lines.lean) · [Prediction](LastFailure/Forward.lean) · [Missing sites](LastFailure/Residues.lean) · [Audit](verify_split168.py) · [Line records](drift-lines.csv)

## What moves on LRLLRRL?

On a blank plane the primitive ant `LRLLRRL` has least positional period 168 and drift (2, −2). Positions start translating at 192,626, the full pose at 192,627 and observations at *T* = 192,632. Lag 840 first passes at *A* = 192,732. The two later interruptions have **no physical left site in common**.

| Failed starts, inclusive | Count | Unequal pairs per start | Left sites |
| --- | ---: | ---: | --- |
| 192,809–192,814 | 6 | 2 | (45, −26), (46, −26) |
| 192,815–192,858 | 44 | 4 | The 2 × 2 block with southwest corner (45, −27) |
| 192,859–192,864 | 6 | 2 | (46, −27), (46, −26) |
| 192,983–193,026 | 44 | 1 | (47, −29) |

The middle 44 starts of the first interruption coincide, after adding 168, with the entire second interruption. The pair of phases 4 and 0 at (45, −27) becomes 1 and 0 at (47, −29). Each second digit is at the partner ten columns east and ten rows south, 840 moves later. These are all **244** unequal comparisons across **100** starts and all copies. Every one occurs in the original rectangle.

[Lean proves the entire schedule](Split168/Schedule.lean). Only lag 840 has gaps after its first pass. Multipliers 1 through 5 of 168 first pass at 192,732. Every larger multiplier first passes at 193,027. Every multiplier passes at every start from 193,027. A passing lag must be one of these multiples with its corresponding displacement. The [general corner lemma](GapTypes/Patch.lean) lets a patch contain several unequal pairs.

## One comparison predicts the timing of a line

Use Tim McNamara’s [rectangle test](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/). For lag *q* use the tight axis-aligned hull of the next *q* departure sites. Copy *j* translates it by *j* times the test displacement *v*. Compare each physical site *z* there with *z + v* one lag later. A clash requires unequal symbols. Copy indices and time increments are nonnegative integers, with positive lags.

Suppose the test succeeds at *A*. It need not be the first success. Suppose positions also translate with period *p* and displacement *d* at every time from *A*. We require no least-period, diagonal or primitivity assumption. The formal statements use the standard square-ant orbit. Below, times *a,b* are **offsets from A**. Lean’s `Span` uses absolute endpoints.

1. Pick one physical site that clashes after the pass. Its copy-zero starts form one nonempty interval *[a,b)* relative to *A*, with *a > 0*. This follows from [single-site classification](LastFailure/Intervals.lean). To see the site in copy *j* at start *S ≥ A*, test whether *S − A + jq* lies in that interval.
2. At *u = z + nd*, for *n ≥ 0*, read the symbols at *u* at time *A* and *u + v* at time *A + q*. If equal, the site never clashes again. If unequal, they stay frozen and **all** its clash times in copy *j* satisfy exactly

   ```text
   a + np ≤ S − A + jq < b + np,    S ≥ A.
   ```

   This is [predict](LastFailure/Forward.lean). Sliding the hull by *n* positional periods establishes translated membership at one time. The [alignment lemma](LastFailure/Lines.lean) uses both adjacent nonmembers to determine both endpoints. Keeping the copy-zero interval unwrapped matters when the translation crosses a lag boundary.
3. If two sites are exactly one full test displacement apart and both clash, the second interval starts one lag later. Its first digit equals the preceding pair’s second digit. The two clashes occur simultaneously in copies *j* and *j + 1* respectively. This is [linked](LastFailure/Residues.lean).

On `LLRL` at lag 384, the (0, 2) pair at (−37, 50) and the (2, 0) pair at (−33, 54) are one full test displacement apart. Their original intervals are [256318, 256470) and [256702, 256854). The second pair is already present in copy one during the first interval. On `LRLLRRL` the displacement between the two highlighted sites is only one fifth of the test displacement. No later copy is involved. [Both statements](Split168/LineStudy.lean) are unconditional from blank.

## How wide intervals exclude whole classes

Let *q = mp*, *m ≥ 1*, with test displacement *md* and *d ≠ 0*. Every start *A + kq*, *k ≥ 0*, succeeds by propagation. A translated interval may end at such a time but may never include it. Write *a − 1 = up + r* with *0 ≤ r < p*, and *W = b − a*. Every occupied forward index *n* satisfies

```text
((u + n) mod m) + floor((r + W) / p) < m.
```

The subtraction of one handles the excluded upper endpoint. Lean proves [this restriction and its contrapositive for the digits](LastFailure/Residues.lean). At most *m − floor((r + W)/p)* classes of *n* modulo *m* are available. When *W ≥ p*, at least one whole forward class must agree at **every** later start. A shorter interval can also exclude a class. Passing the arithmetic test alone says nothing about whether the digits differ.

## What the numerical archive shows

The [original records](opposite-runs.csv) came from the [earlier gap scan](OPPOSITE.md). For each literal rule and multiplier we group physical sites by coset of the subgroup generated by the **full** drift *d*. Dividing the vector by its gcd can merge distinct classes. Each line starts at its earliest recorded member in the drift direction. Its `lo` and `stop` are offsets from the passing time `T + first`, before reduction modulo *q*. The field `digits` records space-separated triples of drift index, left digit and right digit.

| Numerical check | Count |
| --- | ---: |
| Spellings and rule–multiplier combinations | 102 and 460 |
| Physical site records and lines | 29,262 and 5,933 |
| Lines with several sites, and sites on those lines | 3,461 and 26,790 |
| Lines with more than one ordered digit pair | 3,210 |
| Adjacent drift steps, including 33 crossing a lag boundary | 20,789 |
| Pairs one full test displacement apart | 564 |
| Lines at least one period wide | 3,173 |
| Lines attaining the class bound, including 19 wide lines | 124 |

The longest recorded line has 31 sites. The 13 sites of `LLRLRRLRLRRRR` at multiplier 14 beginning at (347, 67) illustrate a sharp bound. The duration is 556, the period 552 and the first offset 546. Shifting 13 times would cover offset 7,728, a required success.

[The verifier](drift_lines.py) reconstructs the original CSV byte for byte, including depths and row order. It tests the bound on every line and the shared digit on every linked pair. This checks the factorisation of a finite input. It does not certify survey completeness or establish the translation hypotheses for all 102 spellings. We make no priority claim for the paths or the rectangle criterion.

## Reproduce

Run these commands in `studies/atlas-cohort` with the pinned Lean toolchain.

```sh
python3 -B verify_split168.py --fresh
python3 -B drift_lines.py --html drift-lines.html
```

The first command also compares the original-rectangle digits on 296 starts by direct replay from blank and rejects changed intervals and depths and a repeated site. Use [the full tracker](PROGRESS.md) to generate the linked companion pages.

```lean
import Split168.LineStudy
open AtlasFrontier
#check LastFailure.Clash.Span.predict
#check LastFailure.Clash.Span.excluded
#check LastFailure.LLRL.together
#check Short19.LRLLRRL.ray
#check Short19.LRLLRRL.distinct
```
