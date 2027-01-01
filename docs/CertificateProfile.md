# Finite-seed certificates · literal-square-draft-2

A draft companion to existing classical-ant formats. Two readers can compare
[the same files](../examples/literal-square-draft-2/cases) using the
[expected results and byte hashes](../examples/literal-square-draft-2/manifest.json).
See the [proposal](https://github.com/nasqret/langton/issues/1#issuecomment-8234267817)
and [independent checks](https://github.com/nasqret/langton/issues/1#issuecomment-8235009374).

Run the tests from the repository root with Python 3.9+ and its standard library.

```sh
python3 -B scripts/test_certificate.py
cases=examples/literal-square-draft-2/cases
python3 scripts/certificate.py "$cases"/llrllr-*.json
python3 scripts/certificate.py --step "$cases/client.json" "$cases/start05-lrll.json"
```

## One file, one claim

```json
{
  "profile": "literal-square-draft-2",
  "word": "LLRLLR",
  "ant": [0, 0],
  "heading": 0,
  "paint": [],
  "claim": {"kind": "translates", "observable": "pose", "period": 18, "shift": [-1, -1], "T": 39},
  "evidence": {"kind": "replay-from-start", "method": "forward-rays-v1", "anchor": 55}
}
```

Use one UTF-8 JSON object without a BOM. Require the exact keys shown for
each variant, with unique names at every level. Only `anchor` is optional.
Object order is free. All numbers are integer tokens (no fraction, exponent,
boolean or quoted number). Parse and compute exactly. Even coordinates beyond
2⁵³ can differ by one. A reader reaching its arithmetic or work limit must
report the limit without rounding, wrapping or inferring falsity.

* `word` is a nonempty string of uppercase L and R. Keep its full length,
  orientation and phase zero, including powers. Never rotate, reflect or shorten it.
* `ant` is an absolute pair [x,y] on ℤ², east and north positive.
  Incoming `heading` 0,1,2,3 means north,east,south,west respectively.
* `paint` lists exactly the initially nonzero cells as [x,y,index] triples
  with 1 ≤ index < length. Use strictly increasing lexicographic order
  on integer coordinates, **x first, then y** for equal x. All unlisted
  cells have index zero. Reject bad triples, duplicate sites, bad order and bad
  phases **before** constructing [Marks](https://github.com/lcww1/turmite-lean-interop/blob/393e7cddb1bf6ad9f1be7057c90de173a84be575/TurmiteInterop/Seeds.lean).
  Then map each to ((x,y), bounded index) and call `seed`. This avoids
  `phaseAt`'s first-entry rule and any modular repair of bad input.
* At clock t, t moves are complete. Write X(t), H(t), B(t,z) for position,
  incoming heading and board phase. Read I(t) = B(t,X(t)) before writing.
  Turn left (−1) or right (+1) modulo four according to word[I(t)], increment
  the departure phase modulo the literal length, then move one unit.

## Claims

For `translates`, require T ≥ 0, period p > 0 and shift v a nonzero integer
pair. The required `observable` selects the equalities for **every** t ≥ T.
Reject an omitted or unknown value, including old draft-1 claims.

| Observable | Required equalities |
| --- | --- |
| `position` | X(t+p) = X(t) + v |
| `pose` | position and H(t+p) = H(t) |
| `observation` | pose and I(t+p) = I(t) as indices, even for identical turns |

No whole-board translation is asserted. T and p suffice as witnesses.
Earliest onset would minimise T for fixed observable, p and v. Least period
would minimise positive p over **all** nonzero shifts and all onsets for that
observable. Neither minimum is a field here.

In [Model](https://github.com/lcww1/turmite-lean-interop/blob/393e7cddb1bf6ad9f1be7057c90de173a84be575/TurmiteInterop/Model.lean), the endpoints are `Translates` and
`Repeats`. For a valid finite seed (`valid_seed`, `painted_seed`),
[same_period](https://github.com/lcww1/turmite-lean-interop/blob/393e7cddb1bf6ad9f1be7057c90de173a84be575/TurmiteInterop/Periods.lean) gives a possibly later observation
tail with the same p and v. Projection gives the converse.
[fixed_period_iff and least_period_iff](https://github.com/lcww1/turmite-lean-interop/blob/393e7cddb1bf6ad9f1be7057c90de173a84be575/TurmiteInterop/Bridge.lean) transfer
eventual position to machine `Observed` and identify the least positive periods.
These results leave the onset free. No such inference is assumed for infinite paint.

The other claim is exactly `{"kind":"no-nonzero-translated-position-tail"}`.
It denies the existence of any T, p and v satisfying the position claim
(`¬ Highway`). Its only evidence in this pilot is the blank LLRR instance below.

## Replay evidence

For `replay-from-start`, let A be `anchor` (default T), with A ≥ T.
To verify a translation, replay from zero through A+p. Check the requested
equalities at every T ≤ t < A, using the claimed p and v. At A require
the translated position and equal incoming heading. Let D be the departure
sites for A ≤ t < A+p, excluding the final landing unless visited earlier
in the block.

* `forward-rays-v1` uses S = D.
* `tight-rectangle-v1` uses S = all lattice sites of the smallest
  axis-aligned box containing D, inclusive of its edges.

For every b in S and every integer k ≥ 0 require

```text
B(A, b + k v) = B(A+p, b + (k+1) v).
```

It suffices to inspect z in support(B(A)) ∪ (support(B(A+p)) − v).
Elsewhere both phases vanish. For every unequal pair at z and z+v, test
whether z = b + k v for any b in S. Divide on a nonzero component of v,
require exact divisibility and k ≥ 0, and check the other component too.
A hit fails the method. A short empirical repeat cannot replace this test.

**Why it works.** The union of rays contains the block and is closed under
adding v. Compare the same trajectory at clocks t and t+p. The shifted pose and phase
agreement on this region persist through each matched read, turn and write.
The second block therefore follows the first shifted by v and stays in the
region. Induct on blocks to continue forever. Project the resulting observation
tail at A and prepend the checked interval [T,A).

For a box this is equivalent to the [full rectangle conditions](https://github.com/lcww1/turmite-lean-interop/blob/393e7cddb1bf6ad9f1be7057c90de173a84be575/studies/atlas-cohort/Eleven/Rectangle.lean).
Outside the box there are no block writes. Once a ray leaves, it cannot re-enter,
so equality forces a constant exterior phase, zero by finite support. This
also forces the last inside phase to be zero. Conversely, overlap agreement,
zero leading phases and a blank exterior along the whole sweep give the displayed equality.
Every enclosing axis-aligned rectangle contains the tight box. Its forward
sweep therefore contains the tight box’s entire forward sweep. If any
rectangle works, the tight box works. Conversely, the tight box itself
is an admissible rectangle.

## Theorem evidence

[llrr-exclusion.json](../examples/literal-square-draft-2/cases/llrr-exclusion.json)
defines the exact `theorem-instance` fields and the only recognised pin.
Require string values except for `allowed_axioms`, an array of strings.
Match every field exactly, including the order of that array. Reordering
names leaves the evidence unmatched. Require LLRR at (0,0), north,
with empty paint. It starts with L and has even length and equal pairs
from phase zero. These are the [PairAligned hypotheses](https://github.com/lcww1/turmite-lean/blob/748bb014b8eb3cdbd3dcae10b881fa91584897d8/TurmiteLean/Highways/PairedReturns.lean#L34).
The theorem rules out a tail indexed by block number and offset, equivalent
to successive p-step translation by induction and division with remainder.
A painted start falls outside this instance.

The [reader](../scripts/certificate.py) only matches hypotheses. To check
the actual [instance](../examples/literal-square-draft-2/LLRR.lean), use
a clean checkout of `lcww1/turmite-lean` at the fixture commit, with its
own Lean 4.34.1. Review the instance against the fixture before compiling.
Never execute arbitrary text from a certificate.

```sh
# From the Interop root, set proof to the separate pinned checkout.
(
set -e
unset ELAN_TOOLCHAIN LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
packet="$PWD/examples/literal-square-draft-2"
cd "${proof:?set proof first}"
test "$(git rev-parse HEAD)" = 748bb014b8eb3cdbd3dcae10b881fa91584897d8
changes=$(git status --porcelain --untracked-files=all)
test -z "$changes" || { echo "Use a clean proof checkout" >&2; exit 1; }
test "$(cat lean-toolchain)" = leanprover/lean4:v4.34.1
version=$(lake env lean --version)
printf '%s\n' "$version" | grep -F 'Lean (version 4.34.1,'
lake build TurmiteLean.Highways.PairedReturns
out=$(mktemp -d)
audit=$(lake env lean -R "$packet" -o "$out/LLRR.olean" "$packet/LLRR.lean")
printf '%s\n' "$audit"
test "$audit" = "'llrr_excluded' depends on axioms: [propext, Classical.choice, Quot.sound]"
LEAN_PATH="$out" lake env leanchecker --verbose LLRR
)
```

The recipe checks the source revision, clean working tree, declared and active
toolchain, and exact axiom output for this pin. It writes the instance build
to a temporary directory. Check the statement in the opened namespace against
the fixture. A matching premise or a finite count of returns alone cannot
establish the exclusion.

## Reports and regression targets

The CLI writes a separate JSON line per input. Identify it by `sha256`
(lowercase hex of the distributed bytes, including whitespace), `checker`,
`version` and `result`. Record `method` when applicable, inclusive
`replayed` clock endpoints, `anchor` for replay, and failure details.
The manifest maps filenames to expected report fields. Its optional
`"mode": "step"` selects a start-only probe and is not a report field.
Compare all listed report fields exactly, including array order. Additional
fields are allowed. The byte hash identifies the input even for invalid JSON.

For `counterexample`, the manifest compares exactly `sha256`, `result`,
`method`, `anchor`, the first failing clock `t` and the ordered `pair`.
Keep the actual `replayed` interval in each report as diagnostic telemetry.
The manifest omits it for counterexamples, including `llrllr-observation-39`.
Readers may check the prefix and the anchor in either order and stop once
the first mismatch is established. All other regression targets retain
their listed replay intervals.

| Result | Meaning |
| --- | --- |
| `invalid-input` | Parsing or shape violation |
| `counterexample` | Actual failed claim comparison at `t`, with both [x,y,heading,index] rows at t and t+p |
| `evidence-not-verified` | Failed sufficient test, unmatched pin/start or resource limit. Truth unresolved by this evidence |
| `finite-only` | Bounded check only. Start-only files omit claim and evidence and require explicit `--step` |
| `hypotheses-match` | Record matched premises and `kernel: not-run` |
| `verified-infinite` | Replay criterion and any prefix passed. Mathematical induction as above, no kernel claim |
| `instance-verified` | Separate kernel report with matched premises, pin, toolchain, declaration and actual axiom audit |

For a counterexample, `pair` contains the two rows in time order. For a
theorem match, `matched` lists the checked premises and `kernel` records
whether Lean ran. Failure details go in `reason`. The two insufficient-evidence
fixtures require `"reset failed"` because the translated pose passes but
the phase comparison fails. Other diagnostic wording is informative.

For these regression files, a passing replay test uses clocks 0 through A+p.
If the anchor pose or reset test fails, search T ≤ t < A+p for the first
mismatch of the requested observable. If none occurs, report
`evidence-not-verified`. The reference reader checks the anchor first and
replays through A+2p−1 on failure before searching this window.

For LLRLLR pose with T=38, [both readers](https://github.com/nasqret/langton/issues/1#issuecomment-8237478461)
find the same rows at 38 and 56, `[[3,-1,0,1],[2,-2,2,5]]`.
The position translates by (−1,−1), but the incoming heading changes from
north to south. This refutes pose at 38 for either anchor.

* At [A=54](../examples/literal-square-draft-2/cases/llrllr-pose-38-anchor-54.json)
  the anchor pose agrees but the ray reset fails at (1,−1), with phases 5 and 2.
  The independent reader reports `[0,72]` and the reference reports `[0,89]`.
  Both intervals are valid.
* At [A=55](../examples/literal-square-draft-2/cases/llrllr-pose-38-anchor-55.json)
  the rays certify the tail from 55. Both readers report `[0,73]`.

**Reader limits.** The Python reader stops decoding when an integer token
exceeds 640 decimal digits, excluding its sign. This happens before field
validation. For example, a 641-digit heading yields `evidence-not-verified`
with `reason` set to `reader budget`, whereas a 640-digit heading reaches
the range check and yields `invalid-input`. The reader also requires
A+2p ≤ 100000 and |S| × (1 + both support sizes summed) ≤ 2000000.
These are implementation limits. A budget result leaves validity unresolved
at the point where checking stopped.

| Blank word | p | v | Position | Pose | Observation |
| --- | ---: | --- | ---: | ---: | ---: |
| LLR | 18 | (−1,−1) | 38 | 39 | 39 |
| LLRLLR | 18 | (−1,−1) | 38 | 39 | 55 |
| RL (white turns right) | 104 | (−2,−2) | 9976 | 9977 | 9977 |

Each onset above has a passing witness and a failed comparison one move
earlier at that lag and drift. LLRLLR at 39 passes as pose using A=55.
At A=39 rays fail, yet pose remains true. Observation from 39 is false
(read mismatches at 50, 51 and 54). At 55 rays pass and the box fails.

For LLR at lag 18, [LLR.rectangles](https://github.com/lcww1/turmite-lean-interop/blob/393e7cddb1bf6ad9f1be7057c90de173a84be575/studies/atlas-cohort/FinalR/LLR.lean)
proves success exactly at 39–51 and from 56 onwards. At lag 36 with twice
the drift it starts at 56. [Background and credit](https://github.com/lcww1/turmite-lean-interop/blob/393e7cddb1bf6ad9f1be7057c90de173a84be575/studies/atlas-cohort/FINAL-R.md).
The Python tests sample 38–159 inclusive, including LLRLLR at lag 18.
The [Client test](https://github.com/lcww1/turmite-lean-interop/blob/393e7cddb1bf6ad9f1be7057c90de173a84be575/examples/Client.lean) checks the painted example and
a conditional prefix argument in Lean. It does not verify JSON or this reader.

The [painted LLR box](../examples/literal-square-draft-2/cases/llr-painted-box.json)
starts one move into the blank walk, with an extra mark at (100,−1) outside
the forward sweep. At T=38 both methods pass. Removing the paint gives a
counterexample at 38. Reversing the two triples gives invalid input.

The two probes contain just the first five fields. Report the initial
`read`, phase `written`, `next_pose` [x,y,heading] and `next_read` after
one move. Client reads 1 and lands at (4,−5) facing east.
[Henrique Balieiro’s Start05](https://github.com/henriquebalieiro/langton-ant-10-squares/blob/cb53a50c7883b03c2c9322c4ca758ef62019e901/four-colours/lean/Start05.lean)
appears as the [agreed LRLL mirror](https://github.com/nasqret/langton/issues/1#issuecomment-8235579651).
The tests explicitly reflect RLRR with paint [[1,0,3]] across x=0.
The traces mirror through 6743, when LRLL is at (−24,−15) facing west.
Removing the paint changes the read at 1 from 3 to 0 and first changes the
pose at 18. Neither probe makes a highway claim.
