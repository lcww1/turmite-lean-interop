"""Build the offline two-snapshot example, checking covers and residue comparisons."""
import argparse
import csv
import json
from math import gcd
from pathlib import Path

from plan_residues import key_for

HERE = Path(__file__).resolve().parent


def read(file):
    with (HERE/file).open() as source:
        return list(csv.DictReader(source))


def examples():
    by_rule = {r['rule']: r for r in read('grouped.csv')}
    raw = read('residue-readings.csv')
    lookup = {(r['rule'],int(r['x']),int(r['y'])): [int(r['start']),int(r['finish'])] for r in raw}
    used = set()
    if len(lookup)!=15 or len(raw)!=15:
        raise ValueError('Expected 15 different cell pairs across three arguments')
    for word,labels,tests,expected in (
        ('LLLLRLLLRRLRRLLL', [(1,230),(13,242),(31,260)], [(0,1,12),(1,2,18)], [(0,0),(0,2),(0,0)]),
        ('LLLLRLLLRRLRRLLL', [(0,179),(18,197),(12,191)], [(0,1,18),(0,2,12)], [(13,26),(0,15),(8,23)]),
        ('LRLRLRRLLLRLRRRR', [(0,128),(-4,128)], [(0,1,4)], [(3,4),(0,3)])):
        row = by_rule[word]
        x,y,w,h,dx,dy,t,p = (int(row[k]) for k in 'west south width height dx dy clock period'.split())
        span = gcd(dx,dy)
        hull = [(a,b) for a in range(x,x+w) for b in range(y,y+h)]
        groups = []
        for (a,b),sums in zip(labels,expected):
            points = [(u,v) for u,v in hull if key_for(dx,dy,(u,v))==key_for(dx,dy,(a,b))]
            cells = [[u,v,*lookup[word,u,v]] for u,v in points]
            used.update((word,u,v) for u,v in points)
            if tuple(sum(c[k] for c in cells) for k in (2,3))!=sums:
                raise ValueError('Endpoint sums')
            groups.append(dict(label=[a,b],cells=cells,sums=sums,r=(sums[1]-sums[0])%len(word)))
        for a,b,k in tests:
            if (labels[b]!=(labels[a][0]+k*(dx//span),labels[a][1]+k*(dy//span))
                    or groups[a]['r']==groups[b]['r']):
                raise ValueError('Comparison')
        for n in range(1,span):
            if not any(k%gcd(n,span)==0 for _,_,k in tests):
                raise ValueError('Uncovered shift')
        yield dict(word=word,hull=[x,y,w,h],span=span,step=[dx//span,dy//span],drift=[dx,dy],
                   groups=groups,tests=tests,t=t,p=p)
    if used!=set(lookup):
        raise ValueError('Unused readings')


def build():
    data = json.dumps(list(examples()),separators=(',',':'))
    return (HERE/'residues.html.in').read_text().replace('__DATA__',data)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.parse_args().output.write_text(build())
