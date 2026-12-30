"""Check one blank replay, the all-lag classification and independent finite tests."""
import argparse
import csv
from pathlib import Path
from subprocess import PIPE

from generate_return60 import WORD, files
from verify_frontier import HERE, run, check_axioms
from verify_gap_blank import numerical, records
from verify_gaps import decider
from verify_short62 import validate

T, P = 560150, 98


def load():
    """Re-expand even the long clear bands, retaining their exact initial waits."""
    sched = {}
    with (HERE/'return60-bands.csv').open() as src:
        for r in csv.DictReader(src):
            lo = int(r['first_multiplier'])
            hi = int(r['last_multiplier'] or 200)
            a, b = int(r['failed_from']), int(r['failed_until'])
            if not 1 <= lo <= hi <= 200 or not 0 <= a < b <= 955:
                raise ValueError(r)
            for m in range(lo, hi+1):
                v = sched.setdefault(m, [])
                if (not v and a) or (v and a <= v[-1][1]):
                    raise ValueError((m, a, b))
                v.append((a, b))
    if set(sched) != set(range(1, 201)):
        raise ValueError('Missing multiplier')
    return sched


def independent(sched, checkout):
    w, t, p, dx, dy, prev = records(False)[WORD]
    if (t, p, dx, dy) != (T, P, 1, 1) or {m: s for m, s in sched.items()
            if m == 1 or len(s) > 1} != prev:
        raise ValueError('Changed numerical prediction')
    numerical((w, t, p, dx, dy, sched), set(sched))
    if checkout:
        # Test both sides of every boundary for the interrupted multipliers
        # and their immediate neighbours, including the unbounded band.
        tests, n = [], 0
        for m in sorted({1, 199} | {m+d for m, s in sched.items() if len(s)>1
                                   for d in (-1, 0, 1)}):
            spans = sched[m]
            starts = {u+j for a,b in spans for u in (a,b) for j in (-1,0)}
            trials = [(t+i, i >= 0 and not any(a <= i < b for a,b in spans))
                      for i in sorted(starts)]
            tests.append(f"test({w!r},{p*m},({m},{m}),{trials!r},(1,-1))")
            n += 2*len(trials)
        decider(checkout, '\n'.join(tests))
        print(n, 'archived checker comparisons including reflected cases')


def check(fresh, combined=False, atlas=None):
    for f, text in files():
        if f.read_text() != text:
            raise ValueError(f)
    imports = ['GapReturn60.Corners'] + (['Sample154'] if combined else [])
    run(HERE, 'lake', 'build', *imports, 'Short62.Emit')
    names = ['blank_prefix', 'verified', 'exterior', 'solver', 'multiples', 'all',
             'corner_iff', 'schedule', 'first', 'start', 'gaps', 'interrupted_iff',
             'width', 'last_return', 'common', 'stabilizes','northwest','obstruction','inverse','from_marks']
    tests = """
namespace AtlasFrontier.GapReturn60.LLLLLLRRLRRR
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
open LastFailure
example : axis.inspect grid at560150 broad ⟨58,-44,22,128⟩ marks.tail = false :=
  by decide +kernel
example : Diagonal.Band.check ⟨33,60,[(0,759)]⟩ axis marks plan 98 73 10 = false :=
  by decide +kernel
example : Diagonal.Band.check ⟨60,60,[(0,759),(815,857)]⟩ axis marks plan 98 73 10 = false :=
  by decide +kernel
example : Diagonal.Band.check ⟨1,24,[(0,73)]⟩ axis marks plan 98 73 10 = false :=
  by decide +kernel
end AtlasFrontier.GapReturn60.LLLLLLRRLRRR
"""
    audit = ['AtlasFrontier.GapReturn60.'+WORD+'.'+s for s in names]
    audit.append('AtlasFrontier.LastFailure.Diagonal.Edges.blocked')
    if combined:
        audit.extend('AtlasFrontier.Sample154.'+s for s in ['census','balance','joint_wrap_iff'])
    check_axioms(HERE, imports, audit, tests)
    for module, name in [('Return60', 'verified'), ('Return60Bands', 'bands'),
                         ('Return60Geometry', 'geometry')]:
        data = run(HERE, 'lake', 'env', 'lean', '--run', module+'Export.lean', stdout=PIPE).stdout
        if data != (HERE/('return60-'+name+'.csv')).read_text():
            raise ValueError('Changed Lean export '+name)
    with (HERE/'return60-verified.csv').open() as stream:
        validate(list(csv.DictReader(stream)), atlas=atlas, roster=[dict(
            rule=WORD, T=T, p=P, dx=1, dy=1, minimum=3, permanent_delay=73,
            box_runs=5, run_bound=5, replay=T+P)])
    if fresh:
        run(HERE, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'GapReturn60.Corners')
    if combined:
        run(HERE, 'lake', 'env', 'leanchecker', '--verbose', 'Sample154')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true')
    parser.add_argument('--combined', action='store_true')
    parser.add_argument('--numerical', action='store_true')
    parser.add_argument('--atlas', type=Path, help='pinned highways.csv')
    parser.add_argument('--decider', type=Path)
    options = parser.parse_args()
    check(options.fresh, options.combined, options.atlas)
    if options.numerical or options.decider:
        independent(load(), options.decider)
