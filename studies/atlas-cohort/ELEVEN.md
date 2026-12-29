# Three onset times for LLLLLLLLRRR

[Lean results](Eleven.lean) · [Walk](Eleven/Walk.lean) · [Rectangle theorem](Eleven/Rectangle.lean) · [Verification](verify_eleven.py) · [Four priorities](PROGRESS.md)

For the primitive word **LLLLLLLLRRR** from the blank plane, the least positional and observational periods both equal **156**. The ant travels two cells east and two north per period. At this lag and displacement, three properties first hold on three consecutive moves.

| First move | Property | Lean proof |
| ---: | --- | --- |
| **178** | The positions translate forever. | [`translates_iff`](Eleven.lean#L43) |
| **179** | The incoming headings and read phases also repeat forever. | [`poses_iff` and `events_iff`](Eleven/Onsets.lean#L70), [`repeats_iff`](Eleven.lean#L54) |
| **180** | A full axis-aligned rectangle satisfies the Lean formulation of Tim McNamara’s propagation conditions. | [`first_rectangle`](Eleven/Onsets.lean#L114) |

The third time concerns a sufficient test for propagation. It is specific to full rectangles and the stated lag and displacement. The test may start later than the repeating observations it certifies.

## Why one corner matters

At move 177 the position is (1, −2). After 156 more moves it is (3, 2), missing the required displacement. At moves 178 and 334 the positions agree after translation. The [two incoming headings and phases](Eleven/Onsets.lean#L30) differ. At 178 the ant faces north and turns right at phase 10, writing 0. At 334 it faces south and turns left at phase 5, writing 6. Both turns send the ant east. The observations now agree after translation, while the cells just left behind carry different phases.

The [verified walk](Eleven/Walk.lean#L66-L85) supplies a certificate from move 179 using a 5 × 7 panel with **one corner omitted**. The corner is exactly the cell just written.

To see why a full rectangle cannot work at 179, consider just three departures.

| Move | Position |
| ---: | --- |
| 179 | (2, −1) |
| 182 | (3, 1) |
| 185 | (1, 0) |

Any axis-aligned rectangle containing these positions also contains (1, −1). This corner translates to (3, 1), inside the same rectangle. The overlap condition would equate the phase at (1, −1) at time 179 with the phase at (3, 1) at time 335. Those phases are **0 and 6**. The [impossibility proof](Eleven/Onsets.lean#L89-L112) covers every placement and enlargement of the rectangle.

Starting one move later removes the bottom row from the bounding box. At 180 the rectangle [1, 5] × [0, 5] satisfies all four conditions. It contains 30 lattice cells. Both opposite corners occur among the departures, so [no smaller rectangle works at 180](Eleven.lean#L82). Every earlier time is ruled out either by the corner mismatch or by failure of the full observations to repeat.

## Flexibility on the same path

The [classification](Eleven/Walk.lean#L82) is unconditional from blank. Lean checks a minimum late visit count of one and an alternative starting phase of one. With the initial pose and the entire position sequence fixed, other tapes can realise least observational period 156*d* for every positive integer *d*, or no observational highway at all. The witnesses may have infinite support. The blank tape itself gives [least observational period 156](Eleven.lean#L33). This contributes one flexible spelling to priority 4.

## What is reused from McNamara

The [pinned Atlas entry](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/rules/11/LLLLLLLLRRR.md) credits the [volunteer Langton’s Ant Project](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1792&fields=895) for the earlier highway report. The volunteer catalogue identifiers are rule 1,792 and highway 174. The Atlas records the drift and the first positional and observational times of 178 and 179 moves. The [survey](../primitive-highways/survey/) predicted flexibility.

Tim McNamara’s [line 987](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/results/decide_all.csv#L987) gives the mirror word `RRRRRRRRLLL`, positional onset 178, period 156 and a successful 35-cell rectangle at 178 + 3 × 156 = **646**. This was a sampled time in [his protocol](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/README.md), with no claim of earliest success. His [checker](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py#L87-L124) uses the bounding box of the period’s departures.

The [Lean formulation](Eleven/Rectangle.lean) follows [McNamara’s four conditions](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/README.md#L15-L25). It checks containment with translated pose, equality on the overlap, a blank leading edge and a blank strip ahead. The strip quantifier is unbounded. `Rectangle.propagate_all` proves persistence throughout each cycle. `Rectangle.readings` gives the event translation at every time from the certificate onwards. `Rectangle.of_checked` recovers these hypotheses from a verified blank entrance and a full panel in the existing [Atlas propagation model](Frontier/Atlas/Propagation.lean).

The CSV supplies parameters and a reported result. We reconstruct the entire blank walk, the panel and its translated overlap. At 646 Lean verifies the literal Atlas word on [7, 11] × [5, 11] and proves [35 cells are necessary](Eleven.lean#L97). The [reflection proof](Eleven/Mirror.lean) exchanges left and right, reverses east and west and preserves every tape phase at corresponding sites. The [mirror certificate](Eleven.lean#L13) follows from the Atlas certificate at 646 by reflection. Its rectangle is [−11, −7] × [5, 11] with drift (−2, 2) in east/north coordinates. Numbering rows southwards as in the source gives [−11, −7] × [−11, −5] with drift (−2, −2). The theorem `returned` checks the reflection back to the Atlas spelling. The [masked entrance at 179](Eleven/Walk.lean#L79) is proved independently of this round trip.

## Reproduction

From the repository root run

```sh
python3 -B studies/atlas-cohort/verify_eleven.py --fresh
```

The verifier audits 44 named declarations, checks 11 complete snapshots and four negative tests, and compares the export to all nine survey fields. An independent walk with unreduced counts reproduces the SHA-256 digest of the [156-departure Atlas trace](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/traces/LLLLLLLLRRR.csv). At 179 it checks 152 ordered phase comparisons on 34 forward rays at 94 distinct sites within the common 14 × 14 write frame. The optional `--fresh` flag requests kernel replay of the complete import closure.

For a separate comparison with McNamara’s original Python implementation add `--mcnamara /path/to/turmite-autoresearch`. The local Git checkout must contain commit `a9dfa4db41fd804621538207b652c955bd8db982`. The verifier checks the digests of the source and CSV before running the original checker in a separate process. It uses the independent count walk as the reference and checks both poses and full tapes after each period. The original Rust dumper is outside this comparison. The pinned checker rejected 178 at clause (a), rejected 179 at clause (b), and accepted 180 and 646. Lean uses none of these Python outputs as hypotheses.

To reuse the general theorem in the Atlas study, `import Eleven.Rectangle`. The reflection lemmas live in `Eleven.Mirror`. For this example, `import Eleven` and open `AtlasFrontier.Verified.LLLLLLLLRRR`.
