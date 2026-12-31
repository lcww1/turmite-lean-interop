# Ten changes between losses

[Lean proof](Sweep48.lean) · [How it works](SWITCH48.md) · [Credit and checks](REVIEW-SWITCH48.md) · [Four priorities](PROGRESS.md)

An ant visits two new corners of its trail. Each arrives without displacing any other corner. One lasts **a single move**. The other lasts **669,636 moves** and loses its place when the ant lands **42 cells away**.

Both events occur on the blank walk of `LLLRLLRRLLLLRRR`. Start at the origin facing north. The northwest frontier consists of every site with no other reached position both as far west and as far north. Use the other three compass orders as well. Count every position up to and including the current head, even on a cell whose colour has returned to zero.

## What changes during the wait?

At **50,331,648** the head is at (168, 566), facing north. There are 31 distinct extreme sites across the four orders. The first 17 lose their places by move 50,352,142. The next original site falls at 52,330,140. All 14 survivors keep their places in between.

These loss times differ by 1,977,998. To see what happens on the **1,977,997 intervening moves**, look beyond the original sites. Lean verifies this complete account for all four orders.

| Move | Change | Total extreme sites after the change |
| ---: | --- | ---: |
| 50,352,143 | Southeast moves one cell east, to (484, 223) | 31 |
| 51,667,423 | Northwest gains (−290, 581) | 32 |
| 52,330,092 | Southeast gains (488, 294) | 33 |
| Seven moves from 52,330,093 through 52,330,137 | The new southeast site gives way to a succession of sites one cell farther east, ending at (495, 294) | 33 |

The [ten exact changes](changes48.csv) include eight replacements. None removes an original site. Northeast and southwest keep exactly the same sites throughout the interval. The counts of earlier departures at individual sites can change.

## The longer lifetime

The last of the [31 original sites](losses48.csv) falls at **52,332,729**. Another 4,330 moves explain the fate of the northwest arrival.

| Landing | Sites displaced | Earlier departures at those sites |
| --- | --- | --- |
| 52,337,058 at (−289, 623) | (−288, 623) and (−289, 622) | 1 and 3 |
| 52,337,059 at (−290, 623) | (−290, 581) and (−289, 623) | 2 and 0 |

The first landing creates a site that survives for just one move. The next landing removes it together with the northwest site that has survived since 51,667,423. The two consecutive pairs involve four distinct sites.

## What remains open?

A corner of the trail and a marked corner of a translating rectangle are different objects. The [terminal rectangle proof](SWITCH-GUARD.md) still requires a connection to its proposed input at 61,587,456. The current proof leaves **9,250,397 moves** to check. The later switch from northeast to southwest remains conditional.

## Other results

* [Seventeen more primitive paths](SHORT1300.md) bring the sample to 348. On a period-28,224 walk the forced sites repeat every third of the displacement. On a period-27,528 walk they require the full displacement.
* [The gain-only walk](GAIN-SIXTY-FOUR.md) reaches 67,108,864. The proposed continuation requires at least 133 more departures on 37 sites.
* [The period-172 walk](PILOT-TWENTY-FOUR.md) reaches 25,165,824. Tightening the starting frame reveals two earlier crossings and saves 3,178 tile slots.

Run `python3 -B switch48.py --output switch48.html` in this directory to explore the ten changes and compare the two lists of 31 landings. The [reader instructions](SWITCH48.md#reproduction) include the linked pages.
