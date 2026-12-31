# One landing, two losses

31 December 2026 · [Full evidence](SWITCH32.md) · [Reusable theorem](../../docs/DoubleLoss.md) · [Review and attribution](REVIEW-SWITCH32.md) · [Programme](PROGRESS.md)

After **33,554,432 moves from blank**, the ant following `LLLRLLRRLLLLRRR` is at (182, 354) facing south. There are **32 extreme sites** across the four corners of its visited region. Lean proves when each one ceases to be extreme. There are only **31 different loss times**.

The tie comes at the very end, in the northwest. A point is extreme there if no other point reached so far lies at least as far north and at least as far west. For 432 consecutive clocks only A and C remain of the original 32 in their respective orders. The last three moves explain why they disappear together.

```text
 y = 543        D         A     34,465,559   start at A
                ↑         ↓     34,465,560   step south to B
 y = 542        C ←────── B     34,465,561   step west to C
                                34,465,562   step north to D
             x = −265    −264
```

D is a previously unreached site one cell west of A and one cell north of C. C loses its place on departure. A loses its place from a distance. Lean proves the head first returns to A **17 moves later**. Returning cannot restore a lost extreme because D remains in the history.

## What generalises

For a mixed word let *k* be the first index, starting at zero, whose turn differs from the first letter. On a joint loss from move four onward, measure the distance from the displaced site away from the head to the landing. Use the sum of absolute coordinate differences. Odd distance means the departing site had *k* previous departures. Even distance means it had none. This also works with elapsed moves from any visit to the remote site.

For this word *k* is three. In the diagram the distance from A to D is one, so C had already seen three departures. The exit to D is its fourth. The [exact histories](SWITCH32.md#how-the-last-two-sites-disappear) confirm this independently.

**Can two pairs disappear on consecutive moves?** This word does so on moves 52 and 53 in the southeast. For any word, consecutive pairs must use the same corner. The first source must turn differently from a fresh site. The next source is fresh. Thus the earlier departure counts are always *k* then zero, and a third pair in a row is impossible. A [five-letter example](../../Tests/DoubleLoss.lean) exercises the proof without the Atlas.

**Do three departures at every extreme prevent a loss from elsewhere?** Already at clock 25, all six extremes have three departures. Move 26 removes two northwest sites together. The [six-site counterexample](SWITCH32.md#can-three-departures-at-every-extreme-prevent-a-loss-from-elsewhere) shows why we need geometry as well as counts.

## The other three results

* [22 more paths from blank](SHORT700.md) raise the total to **3,507 of 4,880** survey spellings. A period-19,680 path admits a 979-digit number of colour assignments on the visited cells of each of infinitely many sections. All sequences of these assignments preserve the path. The readings can even lose eventual periodicity.
* [LLRRLLR through 50,331,648](GAIN-FORTY-EIGHT.md) needs exactly **55 timed records** for all the western departure queries across all prefixes. Any single prefix needs at most nine sites.
* [Five west exits](PILOT-EIGHT.md) determine exactly when one more layer of tiles is needed on the period-172 pilot through **8,388,608** moves. The proof reuses 441 previous endpoints directly.

## How close is the corner switch?

The joint loss concerns the entire visited region. The proposed later switch concerns which corners obstruct a **translated rectangle**. To prove that switch from blank, the current plan requires **27,121,894 more moves** from D to the proposed input of the checked terminal segment. The 17-move return check gives a local trace. We retain D as the full checkpoint. The [later switch](SwitchGuard/Handoff.lean) remains conditional.

Run `python3 -B joint_losses.py --output /new/path/joint-losses.html` in this directory for the interactive walk and the [32 records](losses32.csv). The [verification guide](../../docs/Verification.md#two-successive-joint-displacements-and-the-32-site-census) lists the Lean checks.
