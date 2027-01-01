# When the last shared witness disappears

[Two kinds of loss](LOSS260.md) · [Two necessary waits](COVERS.md) · [Count comparisons](BY-LENGTH.md) · [Blank proofs](Sample427.lean) · [Progress](PROGRESS.md)

Suppose several tests for a highway fail at once. One cell might explain all their failures. Does it still work if we include tests that have **never** succeeded? On one walk a single extra test rules out every shared cell, in two different ways. On another it takes two specific tests together. The proofs of these two results assume the proposed entrance boards.

## Which tests matter?

For a translating walk of least observation period *p* and drift *d*, test each positive multiplier *m* using lag *mp* and drift *md*. A witness is a physical cell in a forward copy of the earlier tight departure rectangle whose phase disagrees with that of its translated partner. Copies can differ across tests. An **interruption** is a failure between two successes. A **wait** is a failure before the first success.

On [LLLRLRLRLLRRLLRL](LOSS260.md), consider starts with at least two interruptions. Adding the waits empties a previously nonempty intersection **exactly at starts 42,918,444 through 42,918,703**. Multipliers 15 and 16 are interrupted. The first wait, 17 for six starts and 19 for the next 254, rules out every shared witness.

* Some sites are **outside every copy** of the waiting rectangle. For example, the site (−66,283) lies too far east for the first copy and too far south for every subsequent copy.
* Others are **inside** but have **equal phases**. The site (−96,251) and its waiting partner both read zero. Its partners for 15 and 16 carry ink.

The [proof](Lost260/Exact.lean) separates the hypotheses. The entrance at 42,917,485 with its 20 boundary marks suffices for the loss interval and the outside example. Two additional nonzero phases are necessary and sufficient for both mechanisms to occur throughout. Eight, including those two, characterize the exact lists, with **364 cell–start pairs of each kind**. In the [full census](Lost260/Census.lean) of 4,524 overlapping starts the intersection is already empty at 286 and remains nonempty and unchanged at 3,978.

On [LRLRLRRLRRRLLRL](COVERS.md), the two sites (469,198) and (470,198) each explain all three or four interruptions. Both are inside every waiting rectangle. Multiplier 22 sees equal phases at the eastern site alone. Multiplier 23 sees equal phases at the western site alone. Every other waiting test sees unequal phases at both. Thus **a collection of waits eliminates every shared cell if and only if it contains 22 and 23**. [Lean](TwoWait.lean) proves this for two windows totalling 360 starts, assuming the entrance at 86,636,585, its exterior and the specified readings.

Both entrances have been matched numerically. Neither has been reached in Lean from blank. Across the earlier 45-walk survey, [numerical replay](wait-covers.csv) splits the 2,000 losses into 1,010 where the first wait suffices, 630 where a later test alone suffices but the first does not, and 360 needing the pair. A [benchmark including kernel replay](MATURE.md) supports trying the 42.9-million entrance before the larger 25-way case.

## How few comparisons can prove a spatial period?

If the drift is *d* primitive steps, a candidate count period *t* dividing *d* must satisfy *d* ∣ *tP*, where *P* is the number of departures. Keep the proper candidates maximal under divisibility. A mismatch at shift *k* excludes the candidates dividing *k*. Since gcd(*d*,*k*) is itself a proper candidate whenever any candidate is excluded, one mismatch can rule out at most one maximal candidate.

The [library theorem](../../docs/VisitResidues.md) proves the resulting minimum number of comparisons for this criterion. For the [18 plans](comparison-minima.csv) it falls from 39 to 22. This counts arithmetic tests. It does not guarantee a detectable mismatch on any given board.

[Two proofs from blank](BY-LENGTH.md) realize the first two plans. On the 22,280-move block, one comparison of two cells read twice establishes spatial count period 42. On the 780-move block, one comparison requires six cells read twice and establishes period 8. Lean proves both cell costs minimal when the entire class inside the departure hull must be read. The shorter test saved time in all six diagonal trials. The westward median rose from 180 to 216 milliseconds.

## The other two priorities

The [seven shorter proofs](SHORT3500.md) and the two residue examples add 33,534,960 moves, bringing the [427-path sample](Sample427.lean) to 270,390,496. At periods [224 and 232](PEAKS232.md) opposite drifts select the same physical corner, the south-east one. The forced site changes between peak windows. All nine additions retain at least one passing lag after the first success.

Of [4,880 spellings](PROGRESS.md), 3,625 now have blank classifications, 885 depend on an entrance and 370 have survey results only. The [period-172 control](PILOT-SIXTY-FOUR.md) reaches 67,108,864 moves from blank. A further 33,275,904 moves separate it from the checked suffix.

## Try the comparisons

From the study directory, run `python3 -B cost_view.py --output minima.html` to toggle the comparisons in each plan. Run `python3 -B loss260.py --output loss260.html` to step through the 260 starts or select the two necessary waits on the other walk. Both pages work offline. The [full tracker](PROGRESS.md) also includes the linked data and earlier examples.

## Credit and verification

The [Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data) credits earlier reports of these highways, including the Langton’s Ant Project. The rectangle test is Tim McNamara’s. The count argument builds on the displacement classes studied by Atharva Jillhewar and McNamara. The [previous survey](WAITS.md) identified the losses. Here we ask which waiting tests are necessary and how few comparisons suffice under a specified criterion. See [attribution](../../NOTICE.md#initial-waits-and-simultaneous-interruptions) and [verification](../../docs/Verification.md#atlas-cohort).
