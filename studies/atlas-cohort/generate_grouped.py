"""Generate the two grouped-residue replays and rolling-hull proofs."""
import argparse
import csv
from pathlib import Path

import generate_short2500wide as wide
from generate_segments import FACES

HERE = Path(__file__).resolve().parent
OUT = HERE / 'Grouped'
# Frame of all departures, positional onset, hull at observation onset, hull runs.
CASES = {
    912: ((-243, -177, 388, 412), 4393986, (-190, 127, 34, 18), 17),
    22500: ((-176, -181, 361, 447), 4386832, (6, 202, 82, 64), 145),
}
# A singleton already needed for the temporal proof can witness
# flexibility on one side of every forced-site comparison as well.
SINGLETONS = {912: (1, 141), 22500: (32, 240)}
RULES = {912: 'LRLRLRRLLLRLRRRR', 22500: 'LLLLRLLLRRLRRLLL'}


def result(r, tag):
    t, p, w, a = (r[k] for k in ('T', 'p', 'rule', 'pos'))
    face = FACES[r['saved'][t][0][2]]
    probes = [2] if p == 912 else [2, 3]
    exclude = ['intro q mem', 'simp only [List.mem_cons,List.not_mem_nil,or_false] at mem',
               'rcases mem with ' + '|'.join('rfl' for _ in probes)]
    for q in probes:
        exclude.append(f'''· change {q}*((orbit band.word {t+p//q}).cell.1-(orbit band.word {t}).cell.1) ≠ band.drift.1
    rw [(Sparse.state_at seg{t+p//q}).1,(Sparse.state_at seg{t}).1]
    decide''')
    cases = '\n  '.join(exclude)
    items = [f'''open TurmiteLean.Highways
theorem boundary : Boundary band {p} {a} {t} :=
  ⟨by decide,
   Sparse.misaligned (p := {p}) seg{a-1} seg{a+p-1} (by decide +kernel),
   Sparse.first (p := {p}) seg{a} seg{a+p} (by decide +kernel),
   Sparse.paired (p := {p}) (n := {t-a-1}) seg{a+1} seg{a+p+1} (by decide +kernel),
   Sparse.different (p := {p}) seg{t-1} seg{t+p-1} (by decide +kernel)⟩

theorem conflicts : Inventory band.word {t} {p} band.drift broad sites := by
  apply Bounds.inventory seg{t} seg{t+p} small allStrips
  rintro z ⟨x,k,hx,rfl⟩ inside
  simp only [Panel.Inside,TurmiteInterop.Replay.Frame.Inside,search,support,broad,grid,band,shift] at *
  omega

theorem excludes : ∀ q ∈ ({probes} : List Nat),
    (q : Int)*((orbit claim.word (claim.obs+claim.lag/q)).cell.1-
      (orbit claim.word claim.obs).cell.1) ≠ claim.drift.1 := by
  {cases}

theorem evidence : Proved claim ∧ Rectangle.Hull claim.word claim.obs claim.lag
    (panelAt broad (Rolling.plan runs) 0) :=
  Short2500Wide.certify (probes := {probes}) (rs := runs)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) boundary
    summary conflicts (Sparse.moved (p := {p}) seg{t} seg{t+p} (by decide +kernel))
    coverage clear (by decide +kernel) excludes rfl steps rolling jumps delays

def result : Record := Sparse.record evidence .{face} seg{t-1} seg{t} rfl
def entry : Short16.Entry := Short16.liftRecord result''']
    imports = ['Short2500Wide.' + tag + n for n in ('Replay', 'Hulls', 'Clear', 'Delays', 'Strips')]
    yield w, wide.module(w, ['Short16.Entry', *imports], items)


def split(r):
    """Refine a constant-hull run if its common intersection omits an edge.

    Consecutive witnesses can certify the same panel. The Lean checker
    counts changes of panel, not the number of proposed witnesses.
    """
    p, t, dx, dy, path, sites = (r[k] for k in ('p', 'T', 'dx', 'dy', 'path', 'sites'))
    cuts = {i - t for i in r['saved'] if i >= t}
    panels = list(wide.windows(path, dx, dy))
    runs = [0] + [i for i in range(1, p) if panels[i] != panels[i - 1]] + [p]
    if len(runs) - 1 != r['runs']:
        raise ValueError('Run count changed')

    def moved(box):
        return (box[0] + dx, box[1] + dy, *box[2:]) if box != wide.EMPTY else wide.EMPTY

    def scan(cells):
        acc = [wide.EMPTY]
        for x, y in cells:
            acc.append(wide.unite(acc[-1], (x, y, 1, 1)))
        return acc

    prefix = scan(path)
    suffix = list(reversed(scan(reversed(path))))

    def refine(i, j):
        panel = panels[i]
        if (wide.unite(suffix[i], moved(prefix[j - 1])) == panel and
                wide.unite(suffix[j - 1], moved(prefix[i])) == panel):
            yield i, j, panel
        else:
            if i + 1 == j:
                raise ValueError('Wrong single-window hull')
            mid = (i + j) // 2
            yield from refine(i, mid)
            yield from refine(mid, j)

    def clear(i, j):
        box = wide.hull(path[i:j])
        if all(not wide.in_sweep(z, box, dx, dy) for z in sites):
            yield i, j, box
        else:
            if i + 1 == j:
                raise ValueError('Departure ray hits a conflict')
            mid = (i + j) // 2
            yield from clear(i, mid)
            yield from clear(mid, j)

    plan = [part for i, j in zip(runs, runs[1:]) for part in refine(i, j)]
    spans = sorted(cuts | {i for i, j, _ in plan} | {j - 1 for i, j, _ in plan})
    pieces = [part for i, j in zip(spans, spans[1:]) for part in clear(i, j)]
    keys = [wide.key_for(dx, dy, z) for z in path]
    witness = SINGLETONS[p]
    if keys.count(witness) != 1:
        raise ValueError('Expected a singleton drift class')
    r.update(plan=plan, pieces=pieces, prefix=prefix, suffix=suffix,
             witness=witness, singleton=keys.index(witness))


def sources(p):
    with (HERE / 'gap-scan.csv').open() as stream:
        r = next(row for row in csv.DictReader(stream) if row['rule'] == RULES[p])
    for k in ('T', 'p', 'dx', 'dy'):
        r[k] = int(r[k])
    if p != r['p'] or p in wide.CASES:
        raise ValueError('Period mismatch or repeated replay configuration')
    wide.CASES[p] = CASES[p]
    try:
        wide.capture(r)
    finally:
        del wide.CASES[p]
    split(r)
    tag = f'Period{p}'
    for part in (wide.blocks, wide.geometry, wide.strips, result):
        for name, text in part(r, tag):
            # Use the generic checker modules directly. Rebind only the
            # generated data modules and the concrete walk namespace.
            text = text.replace('generate_short2500wide.py', 'generate_grouped.py')
            text = text.replace('import Short2500Wide.' + tag, 'import Grouped.' + tag)
            text = text.replace('AtlasFrontier.Short2500Wide.', 'AtlasFrontier.Grouped.')
            if any(n in text for n in ('Scan.', 'Rolling.', 'Bounds.', 'Prune.')):
                text = text.replace('open AtlasFrontier.LastFailure',
                                    'open AtlasFrontier.Short2500Wide\nopen AtlasFrontier.LastFailure')
            yield name, text


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('periods', nargs='*', type=int)
    ap.add_argument('--check', action='store_true', help='compare to tracked sources')
    args = ap.parse_args()
    if not args.check:
        OUT.mkdir(exist_ok=True)
    for p in args.periods or CASES:
        count = 0
        for name, text in sources(p):
            target = OUT / (name + '.lean')
            if not target.exists() or target.read_text() != text:
                if args.check:
                    raise ValueError(f'Generated source mismatch: {target}')
                target.write_text(text)
            count += 1
        print(f'{RULES[p]}: {count} Lean modules', flush=True)
