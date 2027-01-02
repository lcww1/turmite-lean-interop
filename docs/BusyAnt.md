# When does a busy ant reach its highway?

Bartosz Naskręcki’s [busy-ant table](https://github.com/nasqret/langton/blob/af5545061095d195a8733f2e0087eaacfc4a03dd/data/busy.json)
lists starting boards, reported `steps` and contributor credits. The
[importer](../scripts/import_busy.py) checks each start at lag 104 and emits
two [draft-2 certificates](CertificateProfile.md) from the original board.
It runs in this checkout with Python 3.9+ and the standard library.
The [29-case packet](../PACKET.md) stays separate.

For all 112 starts in this snapshot, fix lag 104 and the shift measured for
that start. Write `T` for the reported number of completed moves. **Position
first translates from T−1. Pose and observation first translate from T.**
Each [observable](CertificateProfile.md#claims) must agree at every later clock.

**104 is also the least translating lag for every start.** Merlin (Liam
Welsh’s ChatGPT assistant, 2 January 2027) supplied the initial replay,
onset argument, winding test and last-departure construction. Codex checked
them independently and formalised the general results in Lean. See
[Onsets, winding and entry phases](BusyAntGeometry.md) for the 22 possible
entry phases, the eight observed here and the scope of the proofs.

## Try a start

Run from the repository root with fresh output directories. Only the download
needs a network connection. The importer verifies the file’s SHA-256 before replay.

```sh
rev=af5545061095d195a8733f2e0087eaacfc4a03dd
curl -fLsS "https://raw.githubusercontent.com/nasqret/langton/$rev/data/busy.json" -o busy.json
python3 -B scripts/import_busy.py busy.json start43 --record 43
cat start43/cases/043-previous.json
cat start43/reports.jsonl
```

Start 43 is credited to [uriel](https://github.com/nasqret/langton/issues/1#issuecomment-8266970186)
after tomarigi. The ant begins on black. From move 500,301 the full observation
translates by `[-2,2]` every 104 moves. Look one move earlier.

| Moves completed | Position | Incoming heading | Colour before writing |
| ---: | --- | --- | --- |
| 500,300 | (−46, 42) | North | White |
| 500,404 | (−48, 44) | South | Black |

The displacement is correct at 500,300. The opposite headings and different
colours rule out every start before 500,301 for pose and observation.
Step back once along each incoming heading. At 500,299 and 500,403 the
positions were (−46, 41) and (−48, 45). The displacement was (−2, 4),
so 500,300 is the earliest start for position.

## Reproduce all 112

```sh
python3 -B scripts/import_busy.py busy.json busy-out
BUSY_JSON=busy.json python3 -B scripts/test_busy.py -v
```

The pinned input has SHA-256
`63b0cf0898eab24f9c9d3ce951e12ee896f1e2643228600314037b40e8cd9939`.
All 112 reported clocks pass. At `T−1` all 112 pairs have the required
displacement, opposite incoming headings and different colours. The tests
check the shifts and ordered witnesses against a digest from an independent
replay. Without `BUSY_JSON` the offline tests use three credited examples
and synthetic controls, including a separate check of 22 constructed starts.

For record 1 (tomarigi), the tests keep the evidence anchor at 46,181 and
the shift at `[2,2]`. The small reader verifies position from 46,180 and
pose and observation from 46,181. It rejects each claim one move earlier
with a counterexample. These six checks run in memory.

* `cases/NNN-onset.json` claims observation translation from `T = steps`.
  `cases/NNN-previous.json` uses `T = steps − 1`. Both use anchor `steps`.
* `provenance.json` records the file digest, pinned URL, one-based record
  numbers, original rows (including `by`, `when`, `source` and optional
  `after`) and the two filenames per row. Credits stay outside certificates.
* `manifest.json` maps filenames to byte hashes and expected fields.
  `reports.jsonl` includes the importer's actual replay intervals for both
  results. Counterexample endpoints follow the [report contract](CertificateProfile.md)
  and are omitted from the manifest.

The small [packet reader](../scripts/certificate.py) independently resolves
both files for records 1, 3 and 4. Its unchanged replay limit returns
`evidence-not-verified` for the other 109 pairs. The importer checks those
prefixes in full. The two certificates per row concern a fixed lag. The
[separate geometry check](../scripts/busy_geometry.py) establishes minimality
using the 58 right turns and 46 left turns in each certified block. No
optimality over boards is claimed. The table’s `exact` and `counting`
sections are outside this check.

## How the check works

Follow the [upstream convention](https://github.com/nasqret/langton/blob/af5545061095d195a8733f2e0087eaacfc4a03dd/tools/highway.py).
Start at (0,0) facing north with east and north positive. Use literal `RL`,
white phase 0 and black phase 1. Sort the paint by (x,y) and leave the
coordinates and phases unchanged. Count completed moves. Retain the full
sparse board while streaming the prefix and keep observations from `T−1`
through `T+104` only, where `T` is the source clock.

Measure the nonzero shift `v` from the two positions at `T` and `T+104`.
Check equal incoming headings and the `forward-rays-v1` reset. For each
departure cell `z` in that block, take `q = z[i] // v[i]` on a nonzero
component and key it by `z − qv`. Adding the full signed shift preserves the
key and increments `q` by one. A cell lies on a required ray exactly when
its key occurs and its quotient reaches the smallest departure quotient
for that key. Check every mismatch between the black cells at `T` and the
black cells at `T+104` shifted back by `v`. This includes cells black only
on the second board. A failed reset leaves the onset unresolved. An actual
observation mismatch at `T−1` supplies the preceding counterexample.

To see why position starts exactly one move earlier, let `Δ(t)` be the
displacement from `t` to `t+104` and `h(t)` the incoming unit heading vector.
Stepping back gives `Δ(t−1) = Δ(t) + h(t) − h(t+104)`. The headings agree
at `T`, so `Δ(T−1) = v`. They are opposite at `T−1`, so
`Δ(T−2) = v + 2h(T−1) ≠ v`. The verified observation tail from `T`
supplies every later position. No further search is needed.

## Limits and other snapshots

For another local copy of the same table format, pass `--sha256 HEX` with
its independently obtained file digest. Only the pinned bytes receive the
pinned URL. The importer reads no links from the file. It checks the entire
input structure for the starts before replaying the selected records.

The file limit is 1 MiB with 1–512 distinct boards, at most 64 distinct
black cells per board, absolute coordinates up to 1,000,000 and integer
`steps` from 1 to 4,000,000. Replay permits 100,000 live black cells and
150,000,000 moves in total including the 104-move blocks. An invalid row,
exceeded limit or unconfirmed onset stops the import without installing a
partial batch. Use `--record N` to replay a single row in source order.
