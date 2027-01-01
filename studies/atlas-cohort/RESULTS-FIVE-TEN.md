# How many highway tests can one cell defeat?

Liam Welsh · 1 January 2027

An ant can keep repeating the same turns, readings and writes while a rectangle test that once succeeded fails again. The rectangle includes cells the ant skips. We asked whether one such cell can explain several interruptions at once.

| Blank walk | Period and drift | Simultaneous interruptions | Consecutive starts | Proof |
| --- | --- | ---: | ---: | --- |
| `LRLRRLRRLRRLRLL` | 610, (−7, −5) | 5 | 32 | [Five](RESULTS-FIVE.md) |
| `LLRRRLLRLRLLLRR` | 172, (2, 2) | 10 | 78 | [Ten](RESULTS-TEN.md) |

**One cell suffices at both peaks.** In the second walk, (132, −49) accounts for all 780 interrupted tests at starts 9,622,839 through 9,622,916. For each start, every multiple from five upwards fails there. Multipliers 5 through 14 passed earlier. The rest are still waiting for their first success. The base period continues to pass.

That distinction also matters away from the peak. For 144 starts, the interrupted tests share a witness but including the initial waits removes every common witness. The [complete classification](Ten/Failures.lean) covers the 3,096 starts from observation onset until every multiple succeeds together. The maxima above are specific to these walks.

The [403-walk comparison](SAMPLE403.md) finds exactly three selected primitive walks that lose **all** rectangles after a first success. The [period-220 example](SHORT2500.md) passes for 86 starts, loses 132, and recovers. A reusable [visit-count theorem](../../docs/VisitResidues.md) also lets us settle a spatial period of 420 with just eight cells from two certified snapshots.

These are Lean proofs from blank. The [independent long control](PILOT-FORTY-EIGHT.md) remains conditional beyond its verified prefix. See the [status ledger](PROGRESS.md) for the full accounting and the [verification guide](TEN.md) for the checks.

Tim McNamara supplied the rectangle criterion. The [earlier numerical search](SHARED.md) suggested the examples. The individual notes credit the Atlas and the original volunteer records. For reuse, see the [interruption lemmas](../../docs/Interruptions.md) and [snapshot proofs](../../docs/VisitResidues.md).
