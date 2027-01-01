"""Cross-check the existing numerical survey of interruptions.

Entries in opposite-scan.csv already exclude initially unsuccessful starts.
These counts describe only the recorded intervals and multipliers.
"""
from collections import defaultdict
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent


def intervals(rows):
    """Partition the union by its active set of multipliers."""
    events = defaultdict(list)
    for row in rows:
        m,lo,hi = (int(row[k]) for k in ('m','lo','stop'))
        if not (0 < m and 0 < lo < hi):
            raise ValueError(row)
        events[lo].append((1,m))
        events[hi].append((-1,m))
    start,active = 0,set()
    for t,changes in sorted(events.items()):
        if active:
            yield start,t,tuple(sorted(active))
        for sign,m in sorted(changes):
            if sign<0:
                active.remove(m)
            elif m in active:
                raise ValueError(('Repeated multiplier',t,m))
            else:
                active.add(m)
        start=t
    if active:
        raise ValueError('Open interval')


def main():
    runs=defaultdict(list)
    with (HERE/'opposite-scan.csv').open() as f:
        for r in csv.DictReader(f):
            runs[r['rule']].append(r)
    if len(runs)!=102 or sum(map(len,runs.values()))!=762:
        raise ValueError('Different survey')
    both={w for w,rows in runs.items() if all(any(int(r[k])>0 for r in rows)
                                                for k in ('x_tip','y_tip'))}
    word='LLLRLLRRLLLLRRR'
    if both!={word} or list(intervals(runs[word]))!=[
            (8,122,(1,)),(149,273,(5,)),(273,357,(4,5))]:
        raise ValueError('Changed corner comparison')
    print('Among 102 words in the numerical table, both tips occur for',word,'alone.')
    best={}
    for w,rows in runs.items():
        pieces=list(intervals(rows))
        if sum((b-a)*len(ms) for a,b,ms in pieces)!=sum(int(r['stop'])-int(r['lo']) for r in rows):
            raise ValueError(w)
        best[w]=max(pieces,key=lambda s:len(s[2]))
    short='LRLRRLRRLRRLRLL'
    record='LRLRLRRLLRRRL'
    if (best[short]!=(3016,3048,(3,4,5,6,7)) or
            best[record]!=(5402,5520,tuple(range(62,87))) or
            max(len(x[2]) for x in best.values())!=25):
        raise ValueError('Different targets')
    for w in (short,record):
        a,b,ms=best[w]
        print(w,'first recorded maximum overlap',len(ms),'at offsets',a,'through',b-1,
              'with multipliers',ms[0],'through',ms[-1])


if __name__=='__main__':
    main()
