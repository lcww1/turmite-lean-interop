# What can two snapshots prove?

[Reusable Lean theorem](../../docs/VisitResidues.md) · [Grouped counts](GROUPED.md) · [Initial waits](WAITS.md) · [418 paths](Sample418.lean) · [Progress](PROGRESS.md)

Two cells read at the beginning and end of a 22,500-move block suffice to **prove a spatial count period of 36**. A different question asks whether one physical cell can explain several failed highway tests at a given time. A cell can explain every interruption and still miss a test that has yet to succeed. Both results use the geometry of a translated rectangle.

## How much of a board must we read?

For `LLLLRLLLRRLRRLLL`, the drift in one period is (36,36). Group departures whose positions differ by multiples of that drift. A shift of 12 steps along (1,1) changes a class count from 0 to 2 modulo 16. A shift of 18 takes the same central class to one with residue 0. Every proper divisor of 36 divides 12 or 18. These two comparisons exclude **every** smaller period of the exact counts.

The [proof](Sample418/Cheap.lean) needs the departure hull and both verified boards. One class misses the hull entirely. Only (13,242) and (31,260) need readings. The [second application](GROUPED.md) proves period 8 for a westward drift. In both examples additional arguments prove the same least spatial period for ordered motion, visit counts, allowed phases and forced sites.

The [library theorem](../../TurmiteInterop/ResidueProbe.lean) applies to any finite departure list. The connection to an infinite walk uses a certified translation. An extra [divisibility test](RESIDUE-COST.md#using-the-number-of-departures) uses the number of departures before reading either board. On the next 18 walks it reduces 39 comparisons to 22, conditional on the periods, drifts and residues. For 16 with short traces the combined savings reduce the proposed cost from 212 readings to 112. The other two lack a price.

## What happens when the initial waits count?

Test each positive multiple of the least lag with the corresponding drift. An interruption is a failure between two successes. An initial wait precedes the first success. A witness is a cell in the sweep of the tight departure rectangle whose phase disagrees with its translated partner.

* **All shared cells lost.** On the [ten-way walk](RESULTS-TEN.md), multipliers 2 and 4 share one witness for 78 starts. Multiplier 3 is still waiting, and the cell lies outside its sweep.
* **Exactly one lost, another survives.** On the [five-way walk](Sample418/Partial.lean), multipliers 6 and 7 are interrupted at 272 starts in two windows. Multiplier 8 sees equal phases at one of their shared cells. Lean identifies the only cell removed in each window. The cell (−72,59) always remains.
* **None lost.** For [period 224](WAITS.md#four-corners-from-blank), adding waits preserves every shared witness whenever an interruption occurs. The four three-way peaks force four different cells.

These three statements follow from blank. More generally, if the base test fails on a translating blank tail, [the last disagreement on a ray](GapBlank/Terminal.lean) supplies one cell defeating **every** positive multiple. This stronger property is equivalent to having no passing rectangle at that start. Exactly three of the [418 paths](Sample418.lean) regain it after their first success.

The [45-word comparison](WAITS.md) is numerical. Of 158,224 starts with at least two interruptions, 2,000 lose their last shared cell and 284 lose some but retain at least one. At all 35,774 peak starts the entire nonempty set survives. This observation is specific to the survey. For the largest peak, [Lean proves 25 interruptions at 522 starts](Peak25.lean) and a forced change of witness **conditional on** the entrance at 81,813,319. That entrance remains open.

## What changed in the ledger?

[Thirteen selected walks](SHORT3000.md) and the [two count examples](GROUPED.md) add 44,603,392 replayed moves. The 418 distinct primitive spellings in the detailed sample now cover 236,855,536 moves. All 15 new walks retain at least one passing lag after their first success. At period 264 every multiple works three moves after observation onset. Its one-turn neighbour at period 220 later loses every lag.

[Lean](Sample418.lean) rules out three strict decreases along the four spatial periods on each sample walk. A [separate numerical calculation](spatial418.csv) finds 361 with no decrease and 25, 13 and 19 with only the first, second and third decrease respectively.

Across the [4,880-spelling ledger](PROGRESS.md) the counts are 3,616 classified from blank, 885 conditional on an entrance and 379 survey only. The [independent control](PILOT-FIFTY-SIX.md) reaches 58,720,256 moves. Its checked suffix remains 41,664,512 moves away. This prefix adds no blank classification.

## Credit and verification

The [Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data) records the walks and earlier sources including the Langton’s Ant Project. The rectangle test is Tim McNamara’s. The class-count argument builds on work by Atharva Jillhewar and McNamara. The [earlier overlap survey](SHARED.md) supplied the candidates. Here we study the size of a sufficient count comparison and the effect of including initial waits. See [attribution](../../NOTICE.md#initial-waits-and-simultaneous-interruptions) and the [verification guide](../../docs/Verification.md#atlas-cohort) for details.
