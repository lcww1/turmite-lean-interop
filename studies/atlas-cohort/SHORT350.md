# Waiting more than a period for observations, then eight moves for a rectangle

[First 13](Short350/Pilot.lean) · [All 26](short350-verified.csv) · [Two obstructions](Short350/Delay.lean) · [Long-period verifier](Short350/Pieces.lean) · [263 paths](Short350.lean)

For the primitive rule **`LLLLLRRLRRLR`**, the path begins translating 114 moves before the observations do. Its least position period is 110. The ant then takes another eight moves to reach its first successful rectangle. This breaks a pattern in the [previous 237 verified paths](Short19.lean). Whenever the first wait exceeded a period there, the second lasted at most one move.

All clocks below start at zero on blank, facing north. A position translates if the later positions agree up to displacement at every subsequent time. A pose includes heading and an observation also includes the symbol read. A successful rectangle is a forward agreement certificate in the sense used in [Tim McNamara’s highway decider](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-decider/scripts/decide.py). Lean minimises the start over all positive lags. Each reported replay length is observation onset plus the least position period.

## Two cells on the south edge

[The four clocks](Short350/Delay.lean) are 267,210 for position, 267,211 for pose and relative turns, 267,324 for observations and 267,332 for a rectangle. Each period translates by (−1, 1). Compare the board at the observation onset with the board one period later, shifting each test cell by that displacement.

* For the first eight starts the least rectangle containing the next 110 departures has −19 ≤ x ≤ −13 and 33 ≤ y ≤ 38. Among all cells in this rectangle and its forward translates, exactly **(−14, 33)** and **(−13, 33)** disagree. One is the previous departure and the other is the southeast corner.
* At the next start the south edge rises to 34. No conflict remains anywhere in the forward sweep. From that start onwards a rectangle succeeds at every time.

The [stage counts](Short350.lean) now give seven cases where the first wait exceeds one period. Only this one also has a second wait greater than one. In 34 cases the two waits together exceed one period, including twelve where neither wait does so separately. These counts concern the listed paths. The selection favours short replays and is unsuitable for estimating population frequencies.

## Sliding the departure window

Of the 26 [new paths](Short350/Flexible.lean), 16 attain the bound of 1 + 2(|dx| + |dy|) runs of equal tight rectangles. Nine more change on the final slide to the translated first rectangle. The remaining one, **`LRRRRLRRRLLRRRLR`**, loses one run because two edges change on the same slide. The west edge moves from 34 to 35 as the south edge moves from −51 to −52. This slide takes offset 407 to 408, precisely the first successful start at 320,801. The proof locates the joint change for every choice of tight windows and excludes every other joint change on these 26 paths.

| Selection | Replay moves | Period departures | Four distinct clocks | Immediate rectangle | Delay > period | Runs | Sum of bounds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First 13 | 3,629,404 | 8,274 | 7 | 1 | 1 | 169 | 173 |
| Next 13 | 4,177,734 | 65,424 | 5 | 5 | 0 | 347 | 353 |
| All 26 | 7,807,138 | 73,698 | 12 | 6 | 1 | 516 | 526 |
| With the previous 234 | 20,266,704 | 252,012 | 132 | 57 | 15 | 4,565 | 4,684 |
| Including three targeted paths | 24,815,604 | 252,412 | 133 | 58 | 15 | 4,580 | 4,703 |

The [roster](next-27.csv) contributes the 26 flexible primitive rows with replay lengths above 250,000 and at most 350,000. The separate rigid proposal is excluded. Every new row succeeds at every start from its first rectangle onwards. The combined sample still has [one path with later failures](Short16/Gap.lean). It has 104 changes at the period boundary and 19 joint changes, two at that boundary and 17 in the interior. Thus 4,580 + 104 + 19 = 4,703.

## Checking a 54,280-move period

**`LLLLLLLRRLLRLLL`** has by far the longest period in this sample. The [proof](Short350/LLLLLLLRRLLRLLL.lean) uses 357 pieces of at most 512 departures. The ant translates by (−32, −32) from observation time 253,715. Its 129 runs attain the bound, with first rectangle at 253,892.

1. [Replay](Short350/Terminal.lean) the blank path in tiles to 253,713. Check every digit when switching to dense storage. For each subsequent piece, check its exact departures and tight hull. The forward sweep of every piece avoids all conflicts, which suffices to prove observation translation.
2. [Count](Short350/Pieces.lean) the visits to one translation class across those pieces. Its single occurrence proves minimum multiplicity one. If this period comprised multiple copies of a smaller period, the number of copies would divide both 54,280 and 32, hence be even. The x coordinate would move by −16 after half the period. In fact it moves from −68 to −110.
3. [Verify sliding hulls](Short350/Intervals.lean) using only summaries of the pieces and their translates. For a proposed run of identical windows, every piece meeting the union must fit inside the proposed hull. Pieces wholly in the intersection must witness the four extreme coordinates. This proves tightness for every start in the run. The sufficient tests allow a generator to subdivide where necessary.
4. Apply the existing [conflict schedule](LastFailure/Schedule.lean) and [lag reduction](Short62/Spectrum.lean). The generator supplies no trusted path, board or threshold.

## Attribution and reproduction

The [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) supplies the trajectory proposals and historical credits. Its sources include the Langton’s Ant Project entries for [highway 258](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=2912&fields=895), [highway 2203](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=47582&fields=1023) and [highway 1589 under the whole-word mirror](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30335&fields=1023). We make no claim to discovering these trajectories.

Run from `studies/atlas-cohort`. The first command checks the pilot, the second the 26 additions and 260-path export, and the third the combined census. A single Lean worker reduces peak memory. The twelve ordinary replays in the second group mark intermediate snapshots `noncomputable`. Lean still reduces those constants in proofs and avoids emitting native code for large integers needed only in proofs. The two snapshots used by the diagnostic exporter remain computable.

```sh
export LEAN_NUM_THREADS=1
python3 -B verify_short350.py --pilot
python3 -B verify_short350.py
python3 -B verify_short350.py --combined
```

Add `--atlas PATH` to compare with the pinned `highways.csv`, `--decider CHECKOUT` for the archived checker or `--fresh` to recheck imported proofs. The independent flat replay compares 248 tiled and 360 dense snapshots on the long period. The archived checker tests each new rule and its mirror at the least lag from one step before observation onset through one step after the first pass and again a period after that pass, for 14,296 decisions.

```lean
import Short350.Pilot
open AtlasFrontier.Short350.LLLLLRRLRRLR

#check clocks
#check edge
#check blockers
```
