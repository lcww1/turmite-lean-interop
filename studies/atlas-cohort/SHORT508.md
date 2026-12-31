# One primitive path can carry 1,296 choices every six columns

[First 15](Short508/Pilot.lean) · [All 25](short508-verified.csv) · [Reusable theorem](Short508/Sections.lean) · [Two rows of conflicts](Short508/Delay.lean) · [289 paths](Short508.lean)

For **`LLLLLRLLLLRLLLLL`**, the blank path translates by (6, −6) every 2,320 moves. Far enough along this path, every six columns contain 120 visited sites. Four of those sites each admit six different starting symbols. The other 116 require zero. Choosing a different combination in every group of six columns can change the symbols the ant reads while keeping **every position from time zero**.

On blank, translation begins at 397,996 for position, 397,997 for pose and relative turns, and 398,006 for observations. The first successful rectangle starts at 398,184. Times count physical moves from a north-facing start at the origin. Observations include position, heading and the symbol read. These clocks are for the original blank tape.

## Where the choices are

For x ≥ 54 let r be the remainder of x modulo 6. The [visited region](Short508/East.lean) is exactly

> −50 + r ≤ x + y ≤ −28, with x even when x + y = −28.

Thus the lower edge rises in diagonal coordinate with the remainder and the upper edge has holes. In the six columns from x = 54 through 59 the four sites with choices are **(54, −104), (54, −82), (56, −84) and (58, −86)**. Translate them by (6, −6) for the next group. At (55, −105), one step along the lower diagonal from the first site, the ant never arrives.

Each of the four sites has exactly five departures. The rule starts with five left turns followed by a right. In its cyclic turn word, the phases **0, 11, 12, 13, 14, 15** all begin with five left turns. Only phase zero gives the right turn on departure six. [The visit proof](Short508/Profile.lean) groups all 2,320 departures modulo the full displacement and shows that each other visited class occurs at least six times. Unvisited sites are irrelevant to this count.

## When observations agree

Call the four chosen initial symbols a packet. The [numbering](Short508/Alphabet.lean) gives a bijection between packets and integers from 0 to 1,295. The [coding theorem](Short508/Choices.lean) permits an arbitrary sequence of these integers, with the rest of the tape blank. It also recovers the packets from **every** valid tape following the whole path with the same starting pose.

* The positive observational lags are exactly 2,320 times the positive eventual periods of the packet sequence. For example, alternating two distinct packets gives least observational lag 4,640. A stream with no eventual period gives no observational highway. The construction permits infinite initial support.
* Two such runs have identical observations from some time onward exactly when their packet sequences differ at only finitely many indices. More generally, the first run can agree with the second at a forward offset of 2,320d and displacement (6d, −6d) exactly when the first packet at i + d equals the second at i for all sufficiently large i. No other lag and displacement work.

The [general result](Short508/Sections.lean) applies to any certified translating itinerary. Take one representative of every visited drift class at a common copy index. Increasing the index by one moves this entire section by the drift. `exists_ready` proves a sufficiently late section exists. `Ready.phases` and `Ready.decorate_iff` give the exact independent choices there and on every later section, including for a nonblank reference. `Ready.aligned` compares two tapes by their initial symbols on those sections. This extends the earlier [36 choices per pair of columns](SHORT19.md).

## A 1,428-move wait and two rows of conflicts

**`LLRRLRRRLLLRRL`** has the longest wait between position and observation onset in the 289 paths. The [four clocks](Short508/Delay.lean) are 353,283, 353,284, 354,711 and 354,724. Its least period is 6,112 and its displacement is (0, −24).

Compare the boards at 354,711 and 360,823 with that displacement. The tight rectangle of the next 6,112 departures starts with −2 ≤ x ≤ 19 and −114 ≤ y ≤ −62. Over the entire forward sweep the conflicts occupy two rows, each at x = 4, 5, 6, 15, 16, 17, 18 and 19.

| Offset from 354,711 | North edge | Remaining conflicts |
| --- | ---: | --- |
| 0–6 | −62 | Eight at y = −62 and eight at y = −63 |
| 7–12 | −63 | Eight at y = −63 |
| 13 | −64 | None |

The other three edges stay fixed through offset 13. This comparison uses the same two reference boards throughout. The [rectangle theorem](Short508/Flexible.lean) separately gives the exact passing starts over all positive lags, beginning with offset 13.

## The expanded census

The [roster](next-508349.csv) selects the next 25 flexible primitive paths by observation onset plus least period. The first 15 have replay lengths above 350,000 through 450,000 and the remaining ten extend through 508,349. The separate rigid proposal is excluded. An immediate rectangle succeeds at observation onset.

| Selection | Replay moves | Period departures | Four distinct clocks | Immediate rectangles | Delay > period | Hull runs | Sum of bounds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First 15 | 5,879,377 | 13,116 | 7 | 3 | 0 | 211 | 219 |
| Next 10 | 4,862,888 | 13,274 | 4 | 3 | 0 | 234 | 238 |
| All 25 | 10,742,265 | 26,390 | 11 | 6 | 0 | 445 | 457 |
| With the previous 260 | 31,008,969 | 278,402 | 143 | 63 | 15 | 5,010 | 5,141 |
| Including four targeted paths | 36,066,598 | 279,130 | 144 | 64 | 15 | 5,034 | 5,169 |

A start passes if some positive lag and displacement give a successful rectangle. Every new path passes at every start from its first rectangle onward. The [combined theorem](Short508.lean) retains both interruptions from [Sample264](Sample264.lean). The failing starts after first success are 101,501 through 102,012 for `LLRRRLRLRRLLLR` and 508,773 through 509,044 for `LLRRRLLLLRRLL`, inclusive. No positive lag succeeds at those starts. In 36 paths the wait from position to first rectangle exceeds a period. For 14 of them neither constituent wait does. These are counts of a selected sample.

The new paths have ten changes on the final slide of the period and two [paired slides](Short508/Flexible.lean) where two edges move together. Both paired slides occur strictly after first success. The offsets advance from 101 to 102 for `LRRRLRLRLLLLLR` and from 126 to 127 for `LLRRRLRRLRRRL`. The second also changes at the period boundary. Across all 289, the sum of the bounds 1 + 2(|dx| + |dy|) is 5,169, accounted for by 5,034 hull runs, 114 boundary changes and 21 paired slides. Two pairs coincide with the boundary and 19 are interior.

## Attribution and reproduction

The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) supplies the proposals and historical credits. The Langton’s Ant Project records the two featured trajectories under whole-word mirrors as [highway 2733](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=64479&fields=1023) and [highway 660](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10003&fields=1023). The proofs build on Atharva Jillhewar’s visit classes, Tim McNamara’s [multicolour rank and footprint work](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659) and his [highway decider](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py). See [NOTICE](../../NOTICE.md) for provenance.

Lean built all 25 candidate proofs from source. A second kernel replay from imports covered the nine batches, ten supporting modules, combined census, both CSV exporters and the `LLRRRLRRLLRRLRLL` case. The combined audit checked the axioms of 102 declarations. A full replay of every imported dependency remains optional.

From this study directory use the pilot for the two featured paths, the default for the 285 prefix-selected paths and the combined check for all 289.

```sh
export LEAN_NUM_THREADS=1
python3 -B verify_short508.py --pilot
python3 -B verify_short508.py
python3 -B verify_short508.py --combined
```

The verifier regenerates the certificates, compares Lean’s export, audits theorem axioms and replays the dynamics independently. In one numerical check it writes all 1,296 packets on successive sections and compares 3,425,606 moves with blank. Add `--atlas PATH` for the pinned CSV, `--decider CHECKOUT` for McNamara’s archived checker or `--fresh` for a kernel replay including imported dependencies. The decider check on all 25 paths makes 6,492 decisions, covering both orientations at the least lag from one step before observation onset through one step after first success, plus one further period after that success.

```lean
import Short508.Pilot
open AtlasFrontier.Short508

#check Sections.exists_ready
#check Sections.Ready.decorate_iff
#check Sections.Ready.aligned
#check Choices.visited
#check Choices.code
#check Choices.tails
#check LLRRLRRRLLLRRL.blockers
```
