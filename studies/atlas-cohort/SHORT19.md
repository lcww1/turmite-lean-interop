# Thirty-six choices per pair of columns on one primitive highway

[First ten](Short19/Pilot.lean) · [All nineteen](short19-verified.csv) · [Choice theorem](Short19/Choices.lean) · [234 paths](Short19/Flexible.lean) · [237 paths](Short19.lean) · [Rigid control](rigid19-verified.csv) · [Audit](verify_short19.py)

The ant following `LLLLLLLLLLLRL` (eleven Ls followed by RL) visits every sufficiently far site on its highway at least ten times. Even so, **36 different settings** of four initial symbols per pair of columns preserve the whole position sequence. Each pair can be set independently. The settings determine exactly which lags will eventually repeat the observations.

## How the choices work

Start facing north on blank at (0,0). For [this rule](Short19/LLLLLLLLLLLRL.lean), positions begin translating at move 245,094. Pose and relative turns follow at 245,095, then observations and a passing rectangle at 245,516. Each period of 676 moves shifts by (2,−2). An observation records position, incoming heading and the symbol read before writing.

Look at the initial symbols on an alternative tape with the same starting pose. If the ant departs a site *n* times, the *n* turns starting at that site's symbol must agree with the first *n* turns of the cyclic word. The [standalone module](Short19/VisitPhases.lean) `Short19.VisitPhases` imports only the interoperability library. For any translating path with a `Plan`, the theorem `mem_phases` proves that `phases` enumerates all compatible symbols at a site visited after the transient is clear. It compares the turns with those from the actual initial symbol. The corollary `fits_count` specialises this to blank. It uses the [visit-count theorem](../../TurmiteInterop/VisitCount.lean) and the chronological rank method of Atharva Jillhewar and Tim McNamara. See [attribution and related work](../../NOTICE.md).

Here the strip has **−28 ≤ x + y ≤ −18**. For x ≥ 46 the ant visits every site in it and no sites outside it. Grouping departures by the full drift keeps even and odd x separate. Both give the following counts over the entire walk.

| x + y | −28 | −27 | −26 | −25 | −24 | −23 | −22 | −21 | −20 | −19 | −18 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Departures | 10 | 21 | 33 | 45 | 51 | 52 | 37 | 28 | 27 | 23 | 11 |

The 10 departures at the lower edge allow initial symbols **0, 1 or 12**. The 11 at the upper edge allow **0 or 12**. All nine interior diagonals require zero. For example, symbol 1 produces ten left turns before reaching R. Symbol 12 produces twelve left turns by wrapping around the end of the word.

Take successive pairs of columns (46,47), (48,49), and so on. Call the four boundary symbols in a pair a packet. There are 3 × 3 × 2 × 2 = 36 packets. [Lean](Short19/Choices.lean) proves the following.

* `frequency` and `exact_phase` give all departure ranks and the allowed symbols at each site. Off the strip with x ≥ 46, any valid symbol works.
* `realize` places any sequence of allowed packets on a tape blank elsewhere. It preserves the path from move zero, including the transient.
* `spectrum` and `displacement` apply to **every** valid tape following that whole path. Its positive observational lags are exactly 676*d* with shift (2*d*,−2*d*) for positive eventual periods *d* of its packet sequence. The [path-spectrum theorem](../../TurmiteInterop/PathSpectrum.lean) reduces this to equality of initial symbols on translated sites. Every boundary site is visited and the interior is forced, so equality eventually holds exactly when the packets eventually repeat.

The theorem `alternating` gives least observational lag 1,352 for every alternating pair of distinct allowed packets. A sequence without any eventual period gives none. These choices allow infinite initial support. The blank tape itself gives a constant sequence.

The starting phase matters. Moving the final L to the front gives [L¹²R](SINGLE-RIGHT.md). On a blank board the least period of that walk is 196 and its minimum visit count is eleven. The corresponding values for L¹¹RL are 676 and ten.

## Nineteen additions and a rigid control

The [roster](next-20.csv) selects primitive flexible paths by *T + p*, the first observational onset plus one least position period. The thresholds are 200,000 and 250,000 moves. The fourth clock is the first passing start for [Tim McNamara’s translated-cycler rectangle test](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/) at any positive lag.

| Flexible paths | Replay moves | Sum of periods | Four distinct clocks | Rectangle at T | Delay above p | Rectangle runs | Bound |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First 10 | 1,898,219 | 7,358 | 7 | 2 | 0 | 203 | 206 |
| Next 9 | 2,050,880 | 4,420 | 2 | 5 | 0 | 112 | 117 |
| All 19 | 3,949,099 | 11,778 | 9 | 7 | 0 | 315 | 323 |
| Including the previous 215 | 12,459,566 | 178,314 | 120 | 51 | 14 | 4,049 | 4,158 |
| Including three targeted paths | 17,008,466 | 178,714 | 121 | 52 | 14 | 4,064 | 4,177 |

A run groups successive starts having the same tight rectangle around one period of departures. Eight final slides change the rectangle, accounting for the entire deficit of eight in the new group by the [edge identity](Short38/Edges.lean). No slide among the 11,778 both loses and gains an edge.

For the nineteen additions every start from the first pass onwards passes at some lag. This leaves [one exception](SHORT16.md) among the 237. In particular [LRLLRRL](Short19/LRLLRRL.lean) always has a passing lag from 192,732 onwards, even though lag 840 fails at some later starts.

Among the 237, the wait from positional translation to the first rectangle exceeds *p* in 32 cases. In six the wait to observations alone exceeds *p*, in fourteen the later wait alone does, and in twelve only the sum does. [The census](Short19.lean) also checks that the minimum departure count on a translating tail exceeds four only for the 676-move example above.

The separate [rigid word LLRRLRRLRLRLR](Short19/Rigid.lean) starts translating positions at 4,146,614, pose and turns at 4,146,615, and observations and rectangles at 4,146,620. No nonzero rotation preserves its initial LL. The minimum visit count is two, so any valid tape following the whole path has least observational lag 116 and shift (0,−2). The [tiled replay](Short19/Prefix/LLRRLRRLRLRLR.lean) covers 4,146,613 moves in 254 blocks. A [change of encoding](Short19/LLRRLRRLRLRLR.lean) checks all 49,920 cells before a further 123 moves.

## Provenance and reproduction

The [Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) supplies the trajectory proposals and historical credits. It attributes the 676-move example to MrCamoga’s [rule 6,143, highway 447](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6143&fields=1023) of 23 April 2019. The results here concern compatible initial symbols, clocks and verified classifications. We make no claim to discovery of these trajectories.

Run in `studies/atlas-cohort`. The pilot checks ten, the default checks all nineteen plus the control and the 234-path export, and the combined run includes the three targeted paths. The audit also compares all 4,050 tiled and ten dense control snapshots against a flat replay. It tests all 36 packets in sequence on 792 sites.

```sh
export LEAN_NUM_THREADS=2
python3 -B verify_short19.py --pilot
python3 -B verify_short19.py
python3 -B verify_short19.py --combined
lake env leanchecker --verbose Short19
```

Add `--atlas PATH` for the pinned `highways.csv`, `--decider CHECKOUT` for McNamara’s archived checker, or `--fresh` to replay imported dependencies. The archived checker agreed on 3,054 tests at the least period across the twenty paths and their mirrors. Lean supplies the lower bounds over all positive lags.

For LRLLRRL, Golly 5.0 RuleLoader and the Swift CPU matched 198 full checkpoints. At move 192,800 the ant faces south at (46,−12) with 7,373 nonzero cells. The final canonical SHA-256 is `f57c35342b49428a73caa42da08dae61d57ff25ddb02c01dec9a37becff36cd3`. Another 208 states cover both ends of the lag-840 comparison at 100 interrupted starts and four passing neighbours. Use `--golly DIR` for bridge states in `DIR/run-<step>/state.json`. These are endpoint checks, with no Golly measurement of visit history.

```lean
import Short19.Choices

open AtlasFrontier.Short19
#check mem_phases
example : phases Choices.w 10 0 = [0,1,12] := by decide +kernel
example : phases Choices.w 11 0 = [0,12] := by decide +kernel
example : phases Choices.w 10 2 = [2] := by decide +kernel
#check Choices.frequency
#check Choices.realize
#check Choices.spectrum
#check Choices.displacement
```
