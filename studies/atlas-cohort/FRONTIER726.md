# Atlas frontier classifications through positional lag 726

[Lean results](Frontier726.lean) · [Local computations](LOCAL.md) · [Review](REVIEW726.md) · [Progress](PROGRESS.md) · [Earlier 77](FRONTIER576.md)

**All 55 additions are primitive and flexible on their prepared panels.** This brings the verified list to 690 of 886 frontier spellings, 671 flexible and 19 rigid. Lean proves the first 4,096 moves from blank for each addition. Every numerical entrance matched. The proof connecting each blank prefix to its corresponding panel remains open.

## Meaning of the classification

Fix the entire position sequence starting on the prepared panel. Its least positive translating lag is *p*. For every positive integer *d*, there is a valid initial tape producing those positions with least observational lag *pd*. There is also one with no observational highway. The observation includes heading and phase read. The alternative tapes can have infinite support. No choice of outcome is asserted for a fixed blank tape. See [the precise statements](Frontier/Classification.lean) and the [general theorem](../primitive-highways/Note.md).

For a record in the new list, [`classified`](Frontier726.lean) gives both the prepared result and the blank conclusion under the entrance condition [`Record.Hit`](Frontier/Record.lean). To finish the latter one could prove `Record.Hit` directly. Alternatively, [`resume_plan`](Frontier726/Schedule.lean) reduces the task to the remaining walk from the proved endpoint, with the required bounds, pose and phases. The scheduled prefix removes 4,096 moves from each of those obligations.

## Counting visits

The exact minimum counts departures in an occupied class modulo integer multiples of the full drift. Of the 55 records, 48 have minimum one, four have minimum two, two have minimum three and one has minimum four.

Grouping sites by parallel line discards residues when the displacement is a multiple of a shorter lattice vector. Lean checks this [diagnostic comparison](Frontier726/Residue.lean) on the very same departures. The line minimum is larger for **33 of 55**. In two cases, inserting it into the phase rotation test would hide a genuine alternative.

| Spelling | Least lag | Drift | Exact minimum | Line minimum |
| --- | ---: | --- | ---: | ---: |
| `LLLLLLRLLLLRRRRR` | 672 | (−2, −2) | 4 | 6 |
| `LLLRLRRLRLRLLLLL` | 616 | (4, −4) | 2 | 8 |

For the first rule, offset one agrees with phase zero on four left turns. No nonzero rotation begins with six left turns. The exact count therefore matters to the conclusion. Across the [previous 77](FRONTIER576.md#why-residues-matter) and these 55, there are 83 overcounts and 14 failed line tests. This tests a deliberately coarser method. It does not identify errors in the Atlas.

## Evidence and scope

[Selection](generate_726.py) takes all frontier rows with lag above 576 and at most 726, without filtering the predicted outcome. One word has length 12 and 54 have length 16. Lean checks primitivity, distinct literal spellings and totals on explicit lists. The combined periods have 214,534 departures. The [verifier](verify_726.py) independently checks the subtraction of the earlier 635 spellings from the pinned inventory and compares all nine survey fields.

| New records | Amount |
| --- | ---: |
| Period departures | 35,706 |
| Numerical moves from blank to the 55 proposed entrances | 137,114,358,377 |
| Blank moves proved in Lean | 225,280 |
| Remaining moves in the scheduled proofs | 137,114,133,097 |
| Forward rays | 8,929 |
| Ordered phase comparisons | 242,430 |
| Distinct sites summed separately for each rule | 108,853 |

The [C++ walker](replay_frontier.cpp) started each word from blank. The [entrance checker](verify_frontier.py) compared the bounds, pose and required phases against the Lean export. This study used `--tapes` with the complete set of saved outputs. All [55 receipts](frontier726-replay.csv) matched and changing a required phase caused rejection on every rule. The numerical result checks the entrance conditions on these tapes. It supplies no proof term for the missing suffix.

[Extended.proof](Frontier726/Extended.lean) joins a 256-move opening to a 3,840-move continuation. The join checks the entire board and pose. The [local study](LOCAL.md) explains the transfers between spellings, the 271 translated blocks and the cost of extra checkpoints.

[The cumulative schedule](Frontier726/Schedule.lean) has 670 prefixes covering 703,023 moves. The [partition proof](Frontier726/Coverage.lean) separates the original panel-only set of 20, one flexible and 19 rigid. A [longer opening shared by two words](LOCAL.md#reusing-a-new-proof-for-an-older-word) adds 1,071 moves to the earlier prefixes. The long control has two proofs of one endpoint and contributes only once. Counts across the 4,880-row survey appear in [the programme ledger](PROGRESS.md).

## Reproduction

From the repository root use the pinned Lean version, Python 3.10 or later and a C++17 compiler for numerical replay.

```sh
python3 -B studies/atlas-cohort/verify_continue.py
python3 -B studies/atlas-cohort/verify_726.py --fresh --replay
python3 -B studies/atlas-cohort/progress.py /new/path/progress.csv --tracker /new/path/viewer
```

Use a new CSV path and a new viewer directory. The viewer shows both recent studies. Select an underlined rule to inspect its borrowed opening and translated blocks or to explore the earlier checkpoint planner. Two companion CSVs give the 55 records with their upstream links and the 271 translated intervals.

The main verifier regenerates certificates, checks hashes, compiles the [example](../../docs/LocalReplay.md), audits axioms and reconstructs the proposed states. `--fresh` replays the cumulative Lean proof closure. `--replay` numerically simulates the two shortest entrances. Use `--all-replays` for all 55 or `--tapes DIRECTORY` for saved `RULE.tape` outputs. Without these numerical flags the checker validates the recorded summaries. See the [review record](REVIEW726.md) for the checks actually run.

## Provenance

The [manifest](frontier726-sources.csv) identifies 55 MIT-licensed [Atlas certificates](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases) by Liam Welsh. Only the propagation import and placement of two axiom diagnostics change. These trajectories and propagation proofs come from the Atlas. The visit argument builds on Atharva Jillhewar’s displacement classes and Tim McNamara’s analysis of multicolour highways. The work here applies that argument to the prepared panels, checks the diagnostic grouping and develops reusable local proofs. See [the research note](../primitive-highways/Note.md), [survey credits and data terms](../primitive-highways/survey/README.md#attribution) and [NOTICE](../../NOTICE.md).
