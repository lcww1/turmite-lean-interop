# Four clocks on 26 flexible paths and one rigid path

[First 14](Short26/Pilot.lean) · [All 26](Short26.lean) · [Proof export](short26-verified.csv) · [Rigidity](Short26/Rigid.lean) · [All 128 flexible paths](Sample128.lean) · [Audit](REVIEW58720256.md)

The [preselected list](next-30.csv) uses *T + p*, the first repeating observation time plus one least period. Each row below starts from one north-facing ant on a blank board. A clock counts physical moves before the next departure.

| Primitive flexible paths | Prefix moves | Periods summed | Four distinct clocks | Rectangle at T | Delay greater than p |
| --- | ---: | ---: | ---: | ---: | ---: |
| First 14 through 20,000 | 244,359 | 8,336 | 5 | 3 | 3 |
| Next 12 through 25,000 | 268,231 | 18,106 | 5 | 3 | 2 |
| All 26 | 512,590 | 26,442 | 10 | 6 | 5 |
| With the previous 100 | 1,005,856 | 76,204 | 59 | 27 | 8 |

[Each proof](Short62/Proof.lean) certifies the least positional lag, the visit minimum, a least matching nonzero phase and the set of passing rectangle starts. The inherited [spectrum argument](Short62/Spectrum.lean) gives the earliest starts even allowing alternate positive lags. Pose and relative turn share a clock. For these paths the first rectangle success is permanent. The [LLRL example](GAP-BLANK.md) shows why permanence needs proof.

| Word | Period | Drift | Position | Pose / turns | Observation | Rectangle |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| [LLRRRLRLLRLLLR](Short26/LLRRRLRLLRLLLR.lean) | 6,828 | (−14,−14) | 16,416 | 16,417 | 16,421 | 22,846 |
| [LRLRRLRLLLRLRLRL](Short26/LRLRRLRLLLRLRLRL.lean) | 4,696 | (22,18) | 15,925 | 15,926 | 15,926 | 16,071 |
| [LLLLRLRLLLRRR](Short26/Rigid.lean) | 116 | (0,−2) | 47,702 | 47,703 | 47,782 | 47,822 |

The first row has the longest delay in the sample, **6,425 moves** after observation onset. The third row is the [separate rigid test](rigid-short-verified.csv), outside both flexible samples.

## What rigidity means

For a flexible path, suitable valid initial boards following its entire position sequence can realize every positive multiple of the least positional lag as the least observation lag. Another such board has no eventual observation highway. These boards can have infinite support. The original blank board itself has a repeating observation sequence.

For `LLLLRLRLLLRRR`, the minimum visit count is four. No nonzero cyclic shift agrees on the first four turns. The [negative phase theorem](Short26/Rigidity.lean) therefore yields a **single uniform cutoff** after which every valid board following the entire blank path repeats readings with drift (0,−2) and least observation lag 116. The four numerical onsets in the table are for the blank board alone. The exported alternative field is empty.

## How many times does the box change?

Use one period of consecutive starting times from *T*. A run is a maximal stretch with the same tight departure box. Of the 26 new flexible paths, 18 have the previous departure inside the first box and attain the general run bound. Each of the eight exterior cases loses one run at the final slide. Two of those eight still have a delay caused by another cell. The [sharp theorem](Short26.lean) shows that none of the 26 has simultaneous edge loss and gain.

| Sample | General bound summed | Changing final slides | Paired slides | Runs |
| --- | ---: | ---: | ---: | ---: |
| Previous 100 | 1,716 | 41 | 9 | 1,666 |
| Additional 26 | 554 | 8 | 0 | 546 |
| Two targeted long walks | 14 | 2 | 2 | 10 |
| All 128 | 2,284 | 51 | 11 | 2,222 |

The [joint-wrap theorem](Sample128.lean) identifies exactly the two targeted long cases as having both deductions on the same slide. Their deliberate selection precludes a frequency estimate for a broader population. The proposed [gain without loss](WrapCases/Third.lean) still requires a local entrance and is excluded.

## Reuse

In this study, import just the modules needed for an example.

```lean
import Short26.Rigid
import Short26.LLRRRLRLLRLLLR

open AtlasFrontier.Short26

#check LLLLRLRLLLRRR.rigid
#check LLLLRLRLLLRRR.clocks
#check LLRRRLRLLRLLLR.proved.any_rectangle
```

For batch results import `Short26` for the 26 and 126, or `Sample128` to include the two longer cases. See [verification instructions](REVIEW58720256.md).
