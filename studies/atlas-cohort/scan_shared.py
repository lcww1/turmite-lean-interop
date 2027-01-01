"""Intersect physical disagreement sets at simultaneous interruptions.

Computational evidence about opposite-runs.csv and opposite-scan.csv only.
A physical site counts even if it appears at different copy indices for
different multipliers. Offsets here and in the result are half-open.
"""
import argparse
from collections import Counter,defaultdict
import csv
from io import StringIO
from scan_interruptions import HERE,intervals


def read(name):
    with (HERE/name).open() as f:
        yield from csv.DictReader(f)


def require(test,detail):
    if not test:
        raise ValueError(detail)


def project():
    periods={r['rule']:int(r['p']) for r in read('gap-scan.csv')}
    gaps=defaultdict(list)
    for r in read('opposite-scan.csv'):
        gaps[r['rule']].append(r)
    # The stored interval repeats at spacing q, once for each copy down to zero.
    changes=defaultdict(lambda:defaultdict(list))
    unique=set()
    for r in read('opposite-runs.csv'):
        w=r['rule']
        m,f,x,y,l,h,a,b,j=(int(r[k]) for k in 'm first x y left right lo stop depth'.split())
        q=m*periods[w]
        require((w,m,x,y) not in unique and 0<a<b<=q and j>=0 and l!=h,r)
        unique.add((w,m,x,y))
        for k in range(j+1):
            changes[w][f+a+k*q].append((m,(x,y),True))
            changes[w][f+b+k*q].append((m,(x,y),False))
    require(len(unique)==29262 and set(gaps)==set(changes) and len(gaps)==102,'inputs')
    return gaps,changes


def records(w,table,changes):
    pieces=list(intervals(table))
    peak=max(len(ms) for _,_,ms in pieces)
    # Also reconstruct the whole lag set at every event, including singletons.
    times=sorted(set(changes)|{t for a,b,_ in pieces for t in (a,b)})
    active=defaultdict(set)
    seen=Counter()
    ix=0
    group=[]
    for k,t in enumerate(times):
        for m,z,add in changes[t]:
            require((z in active[m])!=add,(w,m,z,t))
            if add:
                active[m].add(z)
            else:
                active[m].remove(z)
        ms=tuple(sorted(m for m,v in active.items() if v))
        if k==len(times)-1:
            require(not ms and ix==len(pieces),w)
            break
        stop=times[k+1]
        if ix>=len(pieces) or t<pieces[ix][0]:
            require(not ms,(w,t))
            continue
        a,b,expected=pieces[ix]
        require(a<=t<stop<=b and ms==expected,(w,t))
        size=sum(len(active[m]) for m in ms)
        for m in ms:
            seen[m]+=(stop-t)*len(active[m])
        if len(ms)>1:
            sites=set.intersection(*(active[m] for m in ms))
            group.append((stop-t,sites,size))
        if stop<b:
            continue
        ix+=1
        if not group:
            continue
        fixed=set.intersection(*(sites for _,sites,_ in group))
        yield dict(rule=w,lo=a,stop=b,multipliers=' '.join(map(str,ms)),count=len(ms),
                   maximum=peak,tests=(b-a)*len(ms),
                   disagreements=sum(dt*size for dt,_,size in group),
                   no_common=sum(dt for dt,sites,_ in group if not sites),
                   minimum_sites=min(len(sites) for _,sites,_ in group),
                   maximum_sites=max(len(sites) for _,sites,_ in group),
                   fixed=' '.join(f'{x}:{y}' for x,y in sorted(fixed)))
        group=[]
    pairs=Counter()
    for r in table:
        pairs[int(r['m'])]+=int(r['pairs'])
    require(seen==pairs,w)


def scan():
    gaps,changes=project()
    rows=[r for w in sorted(gaps) for r in records(w,gaps[w],changes[w])]
    peaks=[r for r in rows if r['count']==r['maximum']]
    common={}
    for r in peaks:
        w=r['rule']
        sites=set(r['fixed'].split())
        common[w]=common.get(w,sites)&sites
    def total(rs):
        return len({r['rule'] for r in rs}),len(rs),sum(r['stop']-r['lo'] for r in rs),sum(r['no_common'] for r in rs)
    require(total(rows)==(45,464,158224,7824) and total(peaks)==(45,84,35774,0),'totals')
    require(Counter(map(len,common.values()))=={1:28,0:17} and
            Counter(len(r['fixed'].split()) for r in peaks)=={1:79,0:5},'fixed')
    exceptions={r['rule'] for r in rows if r['no_common']}
    require(len(exceptions)==5 and all(common[w] for w in exceptions),'exceptions')
    selected={w:[r for r in peaks if r['rule']==w] for w in common}
    five,=selected['LRLRRLRRLRRLRLL']
    ten,=selected['LLRRRLLRLRLLLRR']
    many=selected['LRLRLRRLLRRRL']
    require((five['tests'],five['disagreements'],five['fixed'])==(160,4342,'-72:59'),'five')
    require((ten['tests'],ten['disagreements'],ten['fixed'])==(780,9126,'132:-49'),'ten')
    require((sum(r['tests'] for r in many),sum(r['disagreements'] for r in many),
             [r['fixed'] for r in many])==(13050,2126468,['-537:-42','','-541:-46','-542:-47']),'25')
    print('Common cell at every recorded maximum start for all 45 words with overlaps.')
    print('Fixed across all maximum starts for 28 words. Away from the peaks 7824 starts have none.')
    out=StringIO()
    wr=csv.DictWriter(out,fieldnames=list(rows[0]),lineterminator='\n')
    wr.writeheader()
    wr.writerows(rows)
    return out.getvalue()


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='regenerate the CSV instead of comparing')
    result=HERE/'shared-scan.csv'
    if parser.parse_args().write:
        result.write_text(scan())
    else:
        require(result.read_bytes()==scan().encode(),result)
