"""Estimate the snapshot reads for 20 conditional count comparisons.

Use only the pinned highway table, the Lean probes and 18 short traces.
For the two missing trace files, report no estimate. No entrance is assumed
to be verified by this calculation.
"""
import argparse
from collections import Counter, defaultdict
import csv
import sys

from pathlib import Path

from generate_triple2000 import rows, block, inputs
from generate_short700 import key_for


def cost(site, bounds, drift):
    """Number of translates of site in a closed bounding rectangle."""
    low, high = None, None
    for a, (l,h), d in zip(site,bounds,drift):
        if d == 0:
            if not l <= a <= h:
                return 0
            continue
        if d < 0:
            a, l, h, d = -a, -h, -l, -d
        start, end = -((a-l)//d), (h-a)//d
        low = start if low is None else max(low,start)
        high = end if high is None else min(high,end)
    return max(0, high-low+1)


def plan(atlas):
    selected = defaultdict(list)
    with Path(__file__).with_name('spatial-probes20.csv').open() as f:
        for r in csv.DictReader(f):
            selected[r['rule']].append(r)
    roster = {r['rule']:r for r in rows(atlas)}
    estimates = []
    for w,probes in selected.items():
        r = roster[w]
        t,p,u,v = inputs(r)
        classes = {}
        for probe in probes:
            d,g,h,k,x,y,b,a = [int(probe[key]) for key in
                                'span gx gy offset x y before after'.split()]
            if (g*d,h*d)!=(u,v) or b%len(w)==a%len(w):
                raise ValueError(w)
            for site,n in [((x,y),b),((x+k*g,y+k*h),a)]:
                key = key_for(u,v,site)
                if classes.setdefault(key,n)!=n:
                    raise ValueError((w,key))
        info = dict(rule=w,replay=t+p,period=p,pairs=len(probes),classes=len(classes),
                    possible_cells='',max_per_class='',reads='')
        if w not in {'LLRLRRLRRRLLLLL','LLRLRRLRRRLLLLLL'}:
            cells = block(atlas,r)
            actual = Counter(key_for(u,v,z) for z in cells)
            bounds = [(min(xs),max(xs)) for xs in zip(*cells)]
            counts = []
            for z,n in classes.items():
                if actual[z]!=n:
                    raise ValueError((w,z,n,actual[z]))
                count = cost(z,bounds,(u,v))
                if count==0 and n:
                    raise ValueError((w,z,bounds))
                counts.append(count)
            info.update(possible_cells=sum(counts), max_per_class=max(counts),reads=2*sum(counts))
        estimates.append(info)
    if len(estimates)!=20 or sum(e['pairs'] for e in estimates)!=42:
        raise ValueError('Count roster')
    return sorted(estimates,key=lambda e:e['replay'])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--atlas', type=Path, required=True, help='Atlas 538579e data directory')
    table=plan(p.parse_args().atlas)
    out=csv.DictWriter(sys.stdout,table[0].keys(),lineterminator='\n')
    out.writeheader()
    out.writerows(table)
