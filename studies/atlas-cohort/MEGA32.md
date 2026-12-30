# A verified blank walk through 33,554,432 moves

[Lean continuation](Mega32/LLRRRRLRRLRLRLRR.lean) · [Endpoint and support](Mega32.lean) · [Previous endpoint](MEGA24.md) · [Four priorities](PROGRESS.md)

After **33,554,432 moves** from blank, `LLRRRRLRRLRLRLRR` is at **(−84, −132), facing south**. Lean proves the [pose](Mega32.lean#L45-L47) and counts **118,165 nonzero cells** on the infinite tape. The [continuation](Mega32/LLRRRRLRRLRLRLRR.lean#L615-L624) reuses the first 25,165,824 moves and verifies a further 8,388,608. Reaching the proposed Atlas entrance at 102,375,435 still requires **68,821,003 moves** followed by an entrance check.

## Four exact frame horizons

The ant writes its departure cell before moving. Each first landing outside a frame therefore ends a valid prefix of writes. The very next write would fall outside. For every row [`exact_horizons`](Mega32.lean#L20-L28) proves that the first *n* writes fit the old frame exactly when *n* ≤ *t*.

| Old frame | First outside position | Clock *t* | Side added | Split of 512 moves |
| --- | --- | ---: | --- | ---: |
| 384 × 368 | (−22, 184) | 28,330,788 | North | 292 + 220 |
| 384 × 384 | (−201, 42) | 30,112,457 | West | 201 + 311 |
| 400 × 384 | (−11, −185) | 30,600,150 | South | 470 + 42 |
| 400 × 400 | (184, −9) | 31,363,303 | East | 231 + 281 |

Each exit adds one strip of 16 × 16 tiles. The [padding theorem](Continue/Bridge.lean) preserves the whole state. Only the northward transfer preserves all the old tile keys. The four splits yield **16,380** full intervals and **eight** shorter ones. The 516 proof blocks end at multiples of 16,384 or at an exit.

## How small can the endpoint be?

At [25,165,824 moves](MEGA24.md), shifting the tile lattice saved 46 tile positions. At this endpoint **shifting the lattice saves none**. The ant has left nonzero cells in all four added strips. The [bounds and four witnesses](Mega32.lean#L49-L90) put the support in the inclusive rectangle **[−210, 190] × [−194, 191]** and force every edge. It spans 401 columns and 386 rows. These exceed 25 × 16 and 24 × 16 respectively, so even a freely placed whole-tile frame needs 26 columns and 25 rows of tiles.

| Constraint | Minimum dimensions | Tile positions | Southwest corner |
| --- | ---: | ---: | --- |
| Keep the inherited lattice | 416 × 400 | 26 × 25 | (−216, −200) |
| Shift either axis, keep whole tiles | 416 × 400 | 26 × 25 | 240 choices |
| Allow partial edge tiles | 401 × 386 | 26 × 25 | (−210, −194) |

The phase at the origin is 14, requiring at least four bits. Applying [the general encoder](Balance/Encode.lean) gives a [necessary and sufficient condition](Mega32.lean#L149-L163) for a frame to represent the final state. This criterion concerns the endpoint alone. The 650 tile positions measure frame capacity. The sparse encoding omits empty subtrees.

For a minimum whole-tile frame the west coordinate ranges from −225 to −210 and the south coordinate from −208 to −194. The [placement lemmas](Mega32.lean#L165-L210) prove an arbitrary integer rectangle has an enumeration of the expected length without duplicates. Applying them here yields exactly **16 × 15 = 240** usable origins. Only (−216, −200) keeps the entire minimum frame inside the replay frame. It is also the only choice on the [inherited lattice](Mega32.lean#L115-L147). The [whole-tile snapshot](Mega32/Compact.lean) therefore reuses the endpoint directly.

Allowing partial edge tiles saves **11,614 logical cells**. Lean [proves minimality and constructs the pruned snapshot](Mega32.lean#L212-L244) on the unique rectangle of **154,786 logical cells**. The last tile column uses a single column of cells, and the last tile row uses two rows.

## Counting nonzero cells

[Lean checks 25 adjacent bands](Mega32.lean#L247-L300) of 16 rows each, with each band offset measured from −200. [`Repack.joinCount`](Repack.lean) requires consecutive offsets when combining the results. The [support enumeration](Mega4.lean#L7-L56) covers the infinite plane without duplicates.

| Row offsets from the south | Nonzero cells per successive band |
| --- | --- |
| 0–79 | 667, 3,448, 4,367, 4,657, 4,733 |
| 80–159 | 5,046, 5,271, 5,691, 5,891, 5,843 |
| 160–239 | 5,600, 5,673, 5,758, 5,711, 5,758 |
| 240–319 | 5,721, 5,473, 5,347, 5,197, 5,036 |
| 320–399 | 4,887, 4,601, 4,096, 3,101, 592 |

An independent Python walk found 126,289 distinct departure sites, including 8,124 sites restored to phase zero at the endpoint. The Lean count of 118,165 measures nonzero support.

## Reproduction

From `studies/atlas-cohort`, run `python3 -B verify_mega32.py`. The optional `--workers 4` permits four concurrent snapshot comparisons. After building, run `LEAN_NUM_THREADS=4 lake env leanchecker --verbose Mega32` to replay the 520 new modules against their built imports. Add `--fresh` to the Python command for a replay of the entire import closure.

The [verifier](verify_mega32.py) regenerates the previous and new sources, checks all 16,388 interval lengths, rejects 15 malformed plans and audits the axiom dependencies of 17,009 named declarations. [Negative tests](Mega32.lean#L304-L353) cover narrow encodings, shifted bounds, stale or missing tiles, bad splits, invalid transfers and pose changes.

A second simulator starts from blank, rotates an integer direction vector and records unreduced visit counts in a dictionary. It independently encodes changed tiles in hexadecimal and cross-checks that representation against a cellwise encoder at every frame change and every 65,536 moves of the extension. Lean checks **16,394 snapshot equations at 16,389 clocks**, including the inherited state, both sides of each transfer and the final whole-tile alias.

The [generator](generate_mega32.py) uses [packed checkpoints](generate_mega8.py). The 16,392 new aligned snapshots contain 8,144,438 occupied tile slots across all clocks. Sharing 80,900 new tile literals and 445 inherited values reduces data expressions from 2,183,120,449 to 302,602,917 bytes (86.14%). This comparison excludes the inherited snapshot, final alias, declaration headers and proof text.

Import `Mega32.LLRRRRLRRLRLRLRR` for the trajectory alone. The root module also exposes the endpoint classification and count.

```lean
import Mega32

open AtlasFrontier.Mega32
open AtlasFrontier.Mega32.LLRRRRLRRLRLRLRR

#check replay
#check endpoint
#check resume
#check exact_horizons
#check pose
#check possible
#check optimal_origins
#check minimum
#check minimal_endpoint
#check support_count
```

## Testing a slow interval

The [block ending at 27,607,040](Mega32/Block27607040.lean) took 212 seconds to compile on the M5 Pro. Many nearby blocks took about 30 seconds under the same concurrent workload. A separate check isolated one interval from 27,596,288 to 27,596,800. The code below tests a single change. It inserts a snapshot at 27,596,544, proves both 256-move halves, then uses `Segment.append` to recover the original 512-move statement. The midpoint comes from the [independent numerical walker](replay_frontier.cpp). Lean verifies it from both sides. The checked-in block retains the direct 512-move proof.

Two exploratory runs on an Apple M2 used Lean 4.37.1 with one Lean thread. Wall times in seconds exclude midpoint generation. The repeat used the commands below with fresh module names and byte-identical source files.

| Whole block | Compile, first run | Replay, first run | Compile, repeat | Replay, repeat |
| --- | ---: | ---: | ---: | ---: |
| Direct | 178.88 | 198.97 | 277.20 | 179.84 |
| One interval split | 23.31 | 22.32 | 20.74 | 21.76 |

The runs shared the machine with other work. The variation in direct compilation time makes the size of the speedup uncertain. Both trials support testing selective splits on further slow blocks. They leave the best general checkpoint spacing open.

<details>
<summary>Reproduce the comparison in a scratch directory after building Mega32</summary>

Run this from `studies/atlas-cohort` with a C++17 compiler. Both trial modules import the same shared data. Each fresh checker process replays just its own trial module.

```bash
set -eu
trial=$(mktemp -d)
c++ -std=c++17 -O3 replay_frontier.cpp -o "$trial/walk"
python3 -B - "$trial" <<'PY'
from pathlib import Path
import subprocess, sys
from generate_sparse import snapshot

out = Path(sys.argv[1])
source = Path('Mega32/Block27607040.lean').read_text()
data = subprocess.check_output([out/'walk'], input=b'LLRRRRLRRLRLRLRR 27596544\n')
header, body = data.split(b'\n', 1)
x,y,h,w,e,s,n = map(int,header.split())
width = e-w+1
assert len(body) == width*(n-s+1)
cells = {(w+i%width,s+i//width):v for i,v in enumerate(body) if v}
mid = snapshot((-200,-184,384,368),4,(x,y,h),cells,True)
prefix = source[:source.index('theorem part27596800')]
suffix = source[source.index('def at27597312'):]
bridge = 'def middle : Snapshot := '+mid+'''
theorem fromStart : Segment grid0 (ant band) at27596288 middle 256 :=
  MovingReplay.certify (by decide +kernel)
theorem toEnd : Segment grid0 (ant band) middle at27596800 256 :=
  MovingReplay.certify (by decide +kernel)
theorem part27596800 : Segment grid0 (ant band) at27596288 at27596800 512 :=
  Segment.append fromStart toEnd

'''
(out/'Direct.lean').write_text(source)
(out/'Split.lean').write_text(prefix+bridge+suffix)
PY
export LEAN_NUM_THREADS=1
export LEAN_PATH="$trial:$(lake env printenv LEAN_PATH)"
for name in Direct Split; do
  time lean --root="$trial" -o "$trial/$name.olean" "$trial/$name.lean"
  time leanchecker --verbose "$name"
done
```

</details>
