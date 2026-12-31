# A 979-digit count of choices on one primitive highway

[First 13](Short700/Pilot.lean) · [All 22](short700-verified.csv) · [Packet theorem](Short700/Packets.lean) · [Count](Short700/Count.lean) · [Concrete path](Short700/Profile.lean) · [311 paths](Short700.lean)

How much can the initial colours change while leaving an ant’s entire path unchanged? For the primitive word `LRLRLRLRRRRRRLLR`, a single transverse section of the tail admits exactly

$$6^{231}\,5^{129}\,4^{456}\,3^{379}\,2^{842}$$

distinct vectors of initial colours. That integer has **979 decimal digits**. Every infinite sequence of these vectors can be realized on the same positional trajectory. The count includes only visited cells, with a fixed choice of section and a fixed order of its sites. It does not count complete initial boards, finite seeds, or highways modulo a time shift.

## Why these choices are independent

The blank run has least positional period 19,680 and displacement $v=(-24,-78)$. The first onsets for position, pose and observation are 645,516, 645,517 and 645,519. The first and permanent rectangle onset is 652,010. Look at the 19,680 departures starting at the observation onset. Two sites belong to the same class when their difference is an integer multiple of the **full** displacement. Dividing by the common factor six would identify distinct sites of the section.

Each class has exactly one representative $k$ with $0\le k_x<24$. Section $i\ge0$ uses the sites $k+(8+i)v$, in the columns from $-192-24i$ through $-169-24i$. Only representatives of visited classes are included. The explicit starting index 8 puts every chosen site beyond the transient. Translation gives each site as many total departures as its class has in the period. The [frequency table](Short700/Frequencies.lean) lists all 2,936 classes. Lean verifies the exact multiset against the blank replay in eight slices of three columns each. The [partition proof](Short700/Columns.lean) includes every departure, even if a proposed key falls outside the expected range.

If a site is used $m$ times, changing its initial phase from zero to $a$ preserves the walk precisely when the next $m$ cyclic turns from $a$ agree with the first $m$ turns from zero. This gives the following phase choices.

| Departures at the site | Classes | Permitted initial phases |
| ---: | ---: | --- |
| 1 | 231 | 0, 2, 4, 6, 13, 14 |
| 2 | 129 | 0, 2, 4, 6, 14 |
| 3 | 161 | 0, 2, 4, 14 |
| 4 | 295 | 0, 2, 4, 14 |
| 5 | 215 | 0, 2, 14 |
| 6 | 164 | 0, 2, 14 |
| 7 | 388 | 0, 14 |
| 8 | 454 | 0, 14 |
| 9–16 | 899 | 0 |

Thus 2,037 sites can vary independently, while 899 are forced. A **packet** is the vector in table order. The [generic proof](Short700/Packets.lean) shows that the Cartesian product lists each possible packet exactly once. Lean computes its size by multiplication, without materializing the list.

## From colours to observations

The earlier [section theorem](Short508/Sections.lean) supports general translating walks. The new `Packets.Census` interface accepts an ordered, positive frequency table whose expansion is a permutation of the period keys. For a walk from blank, `Census.image` identifies all realizable packet streams. `Census.aligned` compares the tails of two streams, including a possible time shift. `Census.spectrum` characterizes all observational lags on the same path.

For this word, [`Profile.code`](Short700/Profile.lean) gives the precise test. An observational lag $q$ is possible for a given stream $f$ exactly when $q=19{,}680d$ for a positive integer $d$, and $f(i+d)=f(i)$ for all sufficiently large $i$. For example, alternating two distinct packets gives least observational period 39,360. A stream that uses a second packet only at square indices has unbounded gaps between those occurrences and hence no eventual observational period. Both choices preserve the positional path. Arbitrary streams may use infinite support.

## The 22 new blank starts

The [fixed roster](next-700000.csv) selects primitive flexible predictions by the cost of reaching observation onset plus one full period. For every new path, a successful rectangle exists precisely from its threshold onward. Before that threshold no choice of lag and displacement succeeds. The first case, `LLRLRLLLRLRLRR`, waits 222 moves from positional to observational onset and another 628 to the first rectangle at 509,078. Both waits exceed half of its 356-move period. Only six of the 311 listed paths have this property.

| Selection | Replay moves | Period departures | Four distinct onsets | Immediate rectangles | Delay > period | Hull runs | Run bound |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First 13 | 7,219,561 | 23,852 | 8 | 2 | 1 | 386 | 393 |
| Next 9 | 5,777,979 | 35,320 | 5 | 0 | 0 | 426 | 429 |
| All 22 | 12,997,540 | 59,172 | 13 | 2 | 1 | 812 | 822 |
| With the previous 285 | 44,006,509 | 337,574 | 156 | 65 | 16 | 5,822 | 5,963 |
| Including four targeted paths | 49,064,138 | 338,302 | 157 | 66 | 16 | 5,846 | 5,991 |

The ten missing runs in the new group all come from hull changes across the period boundary. No new slide changes two edges at once. The [combined sample](Short700.lean) retains the two previously identified paths with interruptions. This selection gives no frequency estimate for the entire Atlas.

## Attribution and verification

The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) supplies these previously reported trajectories and their source history. The Langton’s Ant Project records the featured words as [highway 1992](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=40874&fields=1023) and [highway 846](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13588&fields=1023). The analysis builds on Atharva Jillhewar’s visit classes and Tim McNamara’s [rank and footprint analysis](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659) and [highway decider](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py). See [NOTICE](../../NOTICE.md) for provenance.

The [interval checks](Short700/Runs.lean) prove coverage and count hull changes from the chain of runs. The [piece proof](Short700/Pieces.lean) certifies short consecutive departure hulls and reuses them across sliding windows. The two longest periods, 12,144 and 19,680, use 258 and 467 pieces respectively, each covering at most 256 departures. It keeps the exact position list for the least-period and visit-count tests.

Run these commands in this study directory. The pilot checks the first 13 cases. The default checks the 307 paths selected by replay length. The combined audit includes all 311 paths. Both full audits check the packet theorem.

```sh
export LEAN_NUM_THREADS=1
python3 -B verify_short700.py --pilot
python3 -B verify_short700.py
python3 -B verify_short700.py --combined
python3 -B verify_sample311.py
```

The verifier regenerates the certificates, compares the Lean exports, and audits theorem axioms. The combined audit checks 89 declarations. All 22 path certificates were built from source. A separate Lean kernel replay covered the new supporting and aggregate modules. Use `--fresh` for a more expensive replay including all imported dependencies. The flags `--atlas PATH` and `--decider PATH` select the pinned CSV and an archived McNamara checkout, respectively.

An independent simulation rotates through the permitted symbols for each visited class on six consecutive sections, checking every local option and the resulting path over 921,039 moves. This finite comparison complements the universal Lean proof.

The archived decider agreed on 34,022 checks including reflected trajectories. For each rule the test covers every start from one move before the observation onset through one move after the rectangle onset, plus one period after that onset. It also checks each replayed endpoint independently.

```lean
import Short700.Profile
open AtlasFrontier.Short700
#check Packets.Census.image
#check Packets.Census.aligned
#check Profile.ready
#check Profile.census
#check Profile.strip
#check Profile.visits
#check Profile.permitted
#check Profile.freedom
#check Profile.count
#check Profile.code
```

The [next roster](next-1000000.csv) proposes nine paths through 800,000 moves and eleven further paths through one million. Its last row is the separate rigid control.
