# Review of the 420 study and patch replay

29 December 2026 · [Results](FRONTIER420.md) · [Replay experiments](PATCH.md) · [Progress](PROGRESS.md)

## Independent computational checks

One Codex agent independently subtracted previously covered spellings from the inventory, checked Git object identities and source digests, and replayed all 666 Atlas checkpoint intervals. It checked 38,710 departures, panel closure, signed drift, absence of a shorter cyclic movement lag, primitivity, minima by explicit translated visits and alternative phase offsets. All nine survey fields and all 106 proposed clocks agreed. Its panel audit did not simulate the full blank histories.

A second agent built the reusable patch and support proofs. A third extended the 4,096-step control, proved the frame conversion and ran isolated benchmarks. The main study independently checked each patch against full snapshots. This included the starting states and all intermediate checkpoints. The Python and Lean packing paths use the same coordinate convention. A separate per-cell grouping checks nonzero tiles without integer packing.

The C++ simulation ran every new spelling to its proposed entrance. The comparison used the ray order exported by Lean, verified the pose and rejected a changed required phase for every case. The [receipts](frontier420-replay.csv) retain digests and bounds. The independent simulations furnish evidence for the proposed clocks. The [Lean classification](Frontier420.lean) still has an explicit premise for each blank-start conclusion.

## Claude Code review

Two read-only Claude Code CLI reviews used model identifier `claude-opus-5-5`, with tools disabled. Selected project sources, claims and measurements were supplied as text. This was automated criticism by inspection. Neither pass executed code, surveyed literature or constituted external peer review.

| Review question | Resolution |
| --- | --- |
| Do the 538 prefix records cover the correct subset of 558? | [`partition`, `disjoint` and `unscheduled`](Frontier420/Coverage.lean) identify exactly the first 20, one flexible and 19 rigid. `split_counts` accounts for the five rigid cases already covered in the new interval. The comparison with the pinned 886-entry inventory remains a computational check. |
| Do the reported counts measure changed or occupied tiles? | [`mem_iff`](../../TurmiteInterop/PatchReplay.lean) characterizes the writes. [TileSupport](../../TurmiteInterop/TileSupport.lean) proves exact membership, no duplicates and the length of the support on any trie. [The long example](Frontier420/Long.lean) and [the 106 short examples](Frontier420/Profile.lean) have separate counts. |
| Can a zero-valued cell inflate occupancy? | The walk generator removes zero phases. The independent cell grouping also discards explicit zeros and tests a cleared tile beside an occupied one. [The Lean tests](Patch.lean) cover actual deletion and preservation of remote marks. The count of 16 rules with savings is checked in Python. |
| Can conversion lose keys, or conceal corruption? | [`check_diff`](../../TurmiteInterop/PatchDiff.lean) proves both acceptance and rejection are preserved on pruned endpoints. The verifier compares all 360 retained patches with differences computed in Lean from pairs of full snapshots. |
| Could a different frame or byte count give a misleading result? | The verifier checks the actual 48 × 48 frame, phase width, interval, full states, literal sizes and tile counts. The generator rounds the number of tile columns upward. The measurements separate literal, source and compiled bytes. |
| What can the timings support? | The second review flagged overlapping ranges and different trial conditions. The report identifies the baseline, startup costs, single no-anchor run and contention. The 16,384-move pure-patch measurement finished after the review input was frozen. We report the observed medians without inferring a general speed difference. |
| Does the six-visit example prove a family of periods? | [`Six.six_visits`](Frontier420/Six.lean) returns `Classified … true`. Its [outcome field](Frontier/Classification.lean) supplies the quantifiers over all multiples and the compatible tape without an observational highway. The blank conclusion depends on the entrance. |

See the [reproduction commands](FRONTIER420.md#reproduction) and [benchmark method](PATCH.md#measurement-conditions) for the scope of each check.
