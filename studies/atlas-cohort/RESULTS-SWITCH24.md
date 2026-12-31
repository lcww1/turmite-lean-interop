# An ant can displace a corner from 684 cells away

[Interactive reader](corner_losses.py) · [Three earlier losses](Sweep27/Distant.lean) · [All 27 later losses](losses27.csv) · [How to verify](REVIEW-SWITCH24.md) · [Progress](PROGRESS.md)

A site is extreme for the southeast corner if no other reached site lies at least as far east and at least as far south. One coordinate can tie. The head counts as reached on arrival, while the visit count measures departures strictly before that instant.

For `LLLRLLRRLLLLRRR` starting on blank, the count at an extreme is exact and at most three. If the ant returns to a still extreme three-departure site, the next step displaces it. **A displacement can happen before the ant returns.**

At move **14,019,719**, one eastward step from (353, −355) to (354, −355) displaces exactly two southeast extremes. One is the departure site. The other, (354, 329), has three earlier departures and lies 684 cells north. **Two is the limit across all four corners combined**, counting a site twice if it leaves two frontiers. Here the departure point protects the two western frontiers. The site 684 cells north of the landing protects the northeast. [Only the southeast changes](Sweep27/AllOrders.lean). It loses two sites and gains the landing, shrinking by one. Apart from the departure point, all losses would have to be in the landing column. Of two such sites, one would already have displaced the other. [The general proof](../../docs/CornerLoss.md#all-four-orders-together) works for arbitrary cyclic turn words. It gives a further restriction. **After the first move, at most one corner can lose sites on any given step.**

## A complete later census

At **25,165,824** moves the same ant faces north at (−94, 78). The four frontiers have 27 distinct sites. Of the 25 with three departures, 24 lose their place when the ant departs again. The exception, (446, 395), loses at 27,235,247 when the ant enters its column 50 cells to the south. Its fourth visit is **1,900,796 moves later**. The two lower-count sites also lose from elsewhere.

The [loss table](SWITCH24.md) accounts for every site at the checkpoint. The last disappears from its original frontier at **29,136,120**. Another 32,451,336 moves would reach the cut at 61,587,456. The later northeast and southwest rectangle interruptions still require that connection.

## Three related results

* [25 more primitive paths from blank](SHORT508.md) bring the sample to 289. On one path, four visited sites per six columns allow six independent starting symbols each. The resulting 1,296 choices can vary from strip to strip while every head position stays fixed.
* [LLRRLLR](GAIN-FORTY.md) reaches 42,074,112 moves from blank. Three time-stamped sites suffice for every tested western quadrant query across every prefix in the stated range, and each is necessary.
* [The period-172 pilot](BRIDGE-TRIAL.md) extends one scheduled prefix from 256 moves to 1,048,576. Its entrance remains conditional. In total, **3,485 of 4,880** Atlas spellings have classifications from blank in this project.

The study uses Tim McNamara’s translated-cycler test and the visit-counting approach of Atharva Jillhewar and McNamara. [Sources and limits](REVIEW-SWITCH24.md) distinguish prior work, the formal results and the numerical search.
