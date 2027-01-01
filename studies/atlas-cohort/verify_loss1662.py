"""Replay the conditional LRLRLRRLRRRLLRL census and compare the older survey."""
import argparse
import subprocess
from collections import Counter
from itertools import product

from generate_loss1662 import OUT, CASE, NS, produce, field
from scan_waits import require, read
from verify_frontier import HERE, run, check_axioms


def expand(name):
    result = {}
    for r in read(name):
        if r.get('rule', CASE[0]) != CASE[0]:
            continue
        for i in range(int(r['lo']), int(r['stop'])):
            require(i not in result, (name, i))
            result[i] = r
    return result


def audit(recheck=False):
    names = ('schedule interrupted_at interruptions waiting ink exact_value old cover '
             'constant edges witness bounds tail test sweep common explains family removes '
             'lost partition locate census validated exactly erasers legal pairs single '
             'on_loss classify saturated sharp extract minimum totals individual by_least '
             'absolute breakdown first_wait alternatives choices_count minimal_selections unbounded starts '
             'finite_options pair_iff overlap_range pair_labels mixed_count mixed_options physical proposed delegates')
    check_axioms(HERE, ['Loss1662'], [NS+'.'+n for n in names.split()] + [
        'AtlasFrontier.LastFailure.'+n for n in [
            'GapBlank.Covers.exact_cover', 'Diagonal.Tail.witness_edges', 'Diagonal.reaches_floor']])
    text = run(HERE, 'lake', 'env', 'lean', '--run', 'Loss1662Export.lean',
               stdout=subprocess.PIPE).stdout
    require(text.encode()==(HERE/'loss1662.csv').read_bytes(), 'census differs')
    details = run(HERE,'lake','env','lean','--run','Loss1662Details.lean',
                  stdout=subprocess.PIPE).stdout
    require(details.encode()==(HERE/'loss1662-details.csv').read_bytes(), 'changed phase table')
    from covers import intervals
    require(len(intervals())==26, 'viewer intervals')
    prior, covers, rows = map(expand, ['waits-intervals.csv','wait-covers.csv','loss1662.csv'])
    require(rows.keys()==prior.keys() and len(rows)==12270, 'overlaps')
    gone = {i for i,r in rows.items() if r['shared'] and not r['with_waits']}
    require(gone==covers.keys() and len(gone)==1662, 'loss starts')
    for i,r in rows.items():
        for key in ['interrupted','shared','with_waits']:
            require(r[key].split()==prior[i][key].split(), (i,key,r[key],prior[i][key]))
        if i in gone:
            k = covers[i]
            require(k['first_wait']=='15' and k['minimum']==('1' if r['singles'] else '2')
                    and k['cover']==(r['singles'].split() or ['22 23'])[0], (i,r,k))
    print('Matched all overlaps, shared cells, surviving cells and minimum covers.')
    if recheck:
        for name,src in produce().items():
            require((OUT/name).read_bytes()==src.encode(), name)
        compare(field())


def compare(f):
    """Enumerate pairs directly through the older, larger numerical bound.
    The Lean proof also rules out larger inclusion-minimal covers."""
    require(f.word==CASE[0] and f.bound>67, f.bound)
    types = Counter()
    for r in read('loss1662.csv'):
        i,j = int(r['lo']),int(r['stop'])
        if not r['shared'] or r['with_waits']:
            continue
        z = {tuple(map(int,p.split(':'))) for p in r['shared'].split()}
        waits = range(15, f.bound+1)
        require(all(i<f.first[min(m,f.limit)] for m in waits), i)
        cut = {m:{p for p in z if f.why(f.box(i),m,p)} for m in waits}
        solo = {m for m in waits if cut[m]==z}
        both = {(m,n) for m in waits if m not in solo for n in range(m+1,f.bound+1)
                if n not in solo and cut[m]|cut[n]==z}

        def represented(key):
            proposed = set(map(int,r[key].split()))
            return {m for m in waits if min(m,67) in proposed}

        require(solo==represented('singles') and both==set(product(
            represented('pair_left'),represented('pair_right'))), (i,j))
        types[bool(solo),bool(both)] += j-i
    require(types=={(True,False):1062,(True,True):240,(False,True):360}, types)
    print('Direct singletons and pairs through',f.bound,types)


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',action='store_true',help='regenerate the numerical entrance and pairs')
    p.add_argument('--replay',action='store_true',help='kernel replay against built imports')
    a = p.parse_args()
    run(HERE, 'lake', 'build', 'Loss1662')
    audit(a.input)
    if a.replay:
        run(HERE, 'lake', 'env', 'leanchecker', '--verbose', 'GapBlank.Covers',
            'GapBlank.Slice', 'Loss1662')
