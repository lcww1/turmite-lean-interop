# One loss or two?

[Proof guide](SWITCH40.md) · [Reusable ray test](../../docs/CornerRay.md) · [31 landings](losses40.csv) · [Scope and credit](REVIEW-SWITCH40.md) · [Progress](PROGRESS.md)

On the blank walk of `LLLRLLRRLLLLRRR`, **31 sites are extreme after 41,943,040 moves**. Each has three previous departures. Each loses its place on a different move, just as the ant leaves it. Yet **47 distinct sites** lose their place on those 31 moves.

The extra 16 were all first reached just three moves before they disappeared.

## Two nearly identical landings

Consider the northwest order. A site is extreme if no other reached point is both as far west and as far north. The ant follows the same route round a unit square in both examples.

```text
            ↑                           ×  reached 14 moves earlier
            ·                           │
       D    A ← E                  D    A ← E
       ↑    ↓                      ↑    ↓
       C ←─ B                      C ←─ B

    landing 44,048,792          landing 44,051,712
    C and A lose out           only C loses out
```

On the left the ray due north of A is clear. The new landing D displaces both C and A. On the right an earlier visit already prevented A from being extreme. In either case C rules out every other possible blocker of A to the west. One column decides the result.

Lean proves the [geometric test](../../docs/CornerRay.md) in all orientations. The test must extend beyond the nearest neighbour. On move **5,886** of the same walk, two unvisited cells separate the potential second loss from a blocker. This [small example](Sweep40/Gap5886.lean) can be checked on its own.

There is also a shortcut specific to the 31 landings. The reads at A, B and C are always 0, 3 and 3. Reading 0 at E predicts a pair on all 16 paired moves. Reading 3 predicts a single on all 15 others. But the same walk supplies a [counterexample](Sweep40/Contrast.lean).

| Northwest landing | Reads at E, A, B, C | Nearest earlier visit north of A | Sites lost |
|---|---|---|---|
| 459,604 | 0, 0, 3, 3 | None | C and A |
| 3,740,694 | 0, 0, 3, 3 | 55 cells away | C |
| 44,048,792 | 0, 0, 3, 3 | None | C and A |

## What a local observer misses

Compare **459,604** and **3,740,694** just before the ant steps north. The ant faces west on C in both cases. Centre a 9 × 9 square on C. **All 81 phases agree**, with north at the top.

```text
0 0 0 0 0 0  0  0  0
0 0 0 0 0 0  0  0  0
0 0 0 0 0 0  0  0  0
0 0 0 0 0 1  1  1  1     D A E
0 0 0 0 3 4  4  4  4     C B
0 0 0 0 3 7  7  7  7
0 0 0 0 3 6 10 10  9
0 0 0 0 3 6  8 10 11
0 0 0 0 3 6  6  8 12
```

On both occasions the first 54 cells due north of A were unvisited. At 459,604 the whole ray was clear. At 3,740,694 the ant had already reached (−172, 36) on move 3,740,316. That is the 55th cell. The two outcomes rule out **every test** that uses only the 9 × 9 phases, the heading and those 54 visit flags, even for this fixed approach on this one walk. The [precise statement](SWITCH40.md#why-the-approach-is-insufficient) leaves larger windows open.

## How close is the corner switch?

The last original site, (−274, 607), loses its place on move **44,072,756**. That is 2,129,716 moves beyond the requested checkpoint. These results concern the outer boundary of the full history. The later switch concerns marked corners of translating rectangles. Its proof from blank still needs **17,514,700 moves** to connect to the proposed input of the verified terminal segment.

## Same positions, no observational highway

A different rule in this round gives a concrete separation. For `LLLLLLRRLRRRRRLL`, start from the usual blank setup and change just the following sites to phase one, including the case *n* = 0.

```text
(211 + 42n², −227 − 42n²)      for n = 0, 1, 2, …
```

The [Lean proof](ShortMillion/Edge.lean) shows that this **infinitely marked** start preserves the blank walk at every time. Positions still translate with period 18,996 and drift (42, −42), yet no positive period gives an observational highway. The gaps between successive square indices grow without bound. This is consistent with the finite-support theorem, which applies when the initial board has only finitely many marks.

## Across the other three studies

* [20 additional primitive paths](SHORT-MILLION.md) bring the sample to 331 and the survey ledger to **3,527 of 4,880** proved from blank. For 39 of the 331 the wait from positional translation to the first passing rectangle exceeds a period.
* [LLRRLLR](GAIN-FIFTY-SIX.md) first departs from the tested northwest region at 58,337,301. At 58,720,256 the proposed continuation still needs at least 91 departures on 37 specified sites.
* [The period-172 pilot](PILOT-SIXTEEN.md) exits west and then north. Widening those two edges alone suffices through 16,777,216 moves.

Run `python3 -B ray_losses.py --output ray-losses.html` in this directory to inspect the 31 landings and the three earlier examples.
