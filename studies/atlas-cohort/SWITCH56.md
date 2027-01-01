# From the 32-site checkpoint to the period-124 switch

[Short note](RESULTS-SWITCH56.md) · [Attribution and limits](REVIEW-SWITCH56.md) · [Reusable row theorem](../../docs/CornerRow.md) · [Progress](PROGRESS.md)

The public entry point for the full result is [SwitchJoin.lean](SwitchJoin.lean). It imports the two intermediate studies, [Switch56](Switch56.lean) and [Sweep56](Sweep56.lean). These are optional study targets. A client of the root library needs none of the large replay files.

## Following the proof from blank

All times are numbers of physical moves completed. Use the literal word `LLLRLLRRLLLLRRR` from the all-zero board, starting at the origin facing north. Reached positions include the head at the stated time. A rank counts departures strictly before that time.

| Clock | Physical head | Segment just completed | Result |
| ---: | --- | ---: | --- |
| 52,337,059 | (−290, 623) west | [Previous study](SWITCH48.md) | Two consecutive double losses |
| 58,720,256 | (36, 452) north | 6,383,197 | [All four lists of extremes and departure counts](Switch56/Frontiers.lean) |
| 58,750,130 | (505, 201) south | 29,874 | [The last original extreme has been displaced](Sweep56/Core.lean) |
| 61,587,456 | (−44, −510) north | 2,837,326 | [Input to the final segment](SwitchGuard/Candidate.lean) |
| 62,357,192 | (538, 302) south | 769,736 | [The two-sided entrance](Opposite/SwitchBoundary.lean) |

The three new portions use 390, 2 and 174 replay blocks, respectively. They reuse the previous opening and the already certified final segment. The numerical generator proposes a fresh starting board for each portion. Lean checks the identity of the endpoints when concatenating the segments. It also checks the last board against the full proposed snapshot. No numerical hash or saved simulation is a hypothesis of the final result.

`Joined.final_run` ends at `Candidate.proposed`. The existing `Candidate.accepts` checks the pose and the 1,059 tiles needed by the suffix. The narrow frame protects the remaining sector. The guarded replay transfers 769,664 moves to a smaller projected state. The last 72 establish the entrance including the required infinite blank region. The handoff does not assert that the projected tape equals the complete tape everywhere.

## What happens to the 32 sites?

[Step56.translated](Switch56/Checkpoint.lean) relates the lists to those at 50,331,648. All 31 previous sites have translated counterparts with three departures, with diagonal shifts of magnitude 17, 18 or 22 per coordinate. One additional northwest site has a single departure. The counts by order are five northeast, sixteen southeast, eight northwest and three southwest.

[Loss56.complete](Sweep56/Core.lean) identifies the [32 loss records](losses56.csv) exactly. The times are distinct. For each record, `history` certifies persistence from the checkpoint through the preceding clock and loss at the specified landing. `exact_losses` quantifies over all four orders and all sites at that move. Sixteen landings also remove another site. The [48 displaced positions](Sweep56/Census.lean) are distinct. These are losses on **32 selected moves**, with no claim of only 48 losses over the full interval.

For 31 landings the departing head is the old extreme. A zero in the CSV witness column denotes a pair. A witness of 6 or 14 records how many moves before the landing the blocking site was reached. There are eleven of the former and four of the latter. For just these 31 trials a zero reading four moves before landing is equivalent to losing the companion. The `remote` record uses a separate argument.

### The extra site

[Row56.visit](Sweep56/Early.lean) takes an earlier checkpoint and advances 17 moves to (−309, 602). The rank at 58,720,256 is exactly one. [Row56.one_departure](Sweep56/Birth.lean) therefore excludes every other earlier time at this site. Since a reached competitor persists, an extreme cannot reappear after it is lost. The exact lifetime is the half-open interval [57,355,281, 58,732,216).

At 58,732,215 the two relevant extremes are (−309, 602) and (−324, 601). From that state the new tip moves one column west at offsets

```text
1  2  5  6    25  26  29  30    49  50  53  54    73  74  77
```

[Row56.steps](Sweep56/Row.lean) checks the actual landings. The [two-row argument](../../docs/CornerRow.md) gives precisely the changing northwest sites. Previously reached positions cover every addition under the three other orders. [Row56.every_step](Sweep56.lean) states both gains and losses as equivalences at every transition. In particular the lower point disappears on offset 77 and no other move.

For the [92 samples](trace56.csv), test displacement (−4, 0) over 24 moves. The position matches from 58,732,213 through 58,732,278 inclusive. The heading joins one move later. Inside the matching pose interval, readings fail at exactly 58,732,270, 58,732,274 and 58,732,278. These are finite windows with both boundary comparisons checked. The four eight-sample traces start at 58,732,214 + 24k for k = 0, 1, 2, 3. Their seventh positions displace one, one, one and two extremes respectively.

## From an entrance to all possible lags

[SwitchRecord](SwitchJoin/Entry.lean) recovers the previous positions from the projected suffix and compares them with departures 122 and 123 of the first period. At 62,357,190 the lag-124 position test fails. One move later positions align, but the headings differ. The existing translation and spectrum proofs exclude an earlier start at another positive lag. The visit minimum is one and the least alternative phase is one. The [export](SwitchJoinExport.lean) uses the same typed record as the short studies.

The [earlier schedule](Opposite/SwitchSchedule.lean) classifies every lag assuming the entrance. [SwitchRecord.interrupted](SwitchJoin/Law.lean) adds an earlier and a later success at the **same** lag and displacement. Its reverse implication supplies both witnesses. [SwitchRecord.totals](SwitchJoin/Counts.lean) counts the resulting distinct lag lists. The unbounded equivalence rules out omitted clocks or multipliers. [SwitchRecord.parallel](SwitchJoin/Overlap.lean) specializes the [certified contacts](Opposite/SwitchCorners.lean) to the three subintervals of the overlap. [Joined](SwitchJoin.lean) supplies every remaining premise from blank.

```lean
import SwitchJoin

open AtlasFrontier.SwitchGuard

#check Switch56.each
#check Loss56.exact_losses
#check Loss56.sharp
#check Row56.lifetime
#check Row56.every_step
#check Row56.observations
#check Row56.losses
#check Joined.clocks
#check Joined.classified
#check Joined.schedule
#check Joined.interruptions
#check Joined.which_corner
#check Joined.lags_at
#check SwitchRecord.totals
#check Joined.simultaneous
#check Joined.marks
#check Joined.no_fixed_corner
#print axioms Joined.no_fixed_corner
```

## Reproduce

Run in `studies/atlas-cohort` with the pinned Lean toolchain, Python and a C++17 compiler. See the [verification guide](../../docs/Verification.md#the-corner-switch-from-blank) for shorter checks.

```sh
export LEAN_NUM_THREADS=2
python3 -Bu verify_switch56.py --numerical --replay
lake env lean --run SwitchJoinExport.lean
python3 -B switch56.py --output switch56.html
```

The default checker regenerates the replay sources, checks the tables, builds the three roots and audits the exported declarations. The optional numerical pass counts actual departures from blank. The optional replay checks these 630 new study modules against their imports. Use `--fresh` in place of `--replay` to replay the entire imported proof history, a much larger job.
