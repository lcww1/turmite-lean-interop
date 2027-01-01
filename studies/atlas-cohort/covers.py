"""Build the offline experiment from the two Lean exports."""
import argparse
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
from scan_waits import HERE, read, require


def intervals():
    details = {}
    for row in read('loss1662-details.csv'):
        lo,x,y,m,a,b = [int(row[k]) for k in ('lo','x','y','m','base','partner')]
        inside,hit = (row[k]=='true' for k in ('inside','hit'))
        require(hit==(inside and a!=b), row)
        key = (lo,x,y,m)
        require(key not in details, key)
        details[key] = a,b if inside else -1
    out = []
    totals = Counter()
    for r in read('loss1662.csv'):
        if not r['shared'] or r['with_waits']:
            continue
        i,j = int(r['lo']),int(r['stop'])
        active,solo,left,right = (list(map(int,r[k].split())) for k in
                                  ('interrupted','singles','pair_left','pair_right'))
        sites = []
        for z in r['shared'].split():
            x,y = map(int,z.split(':'))
            readings = [details.pop((i,x,y,m)) for m in range(15,68)]
            a = readings[0][0]
            require(all(k==a for k,_ in readings),z)
            sites.append([x,y,a,[v for k,v in readings]])
        keep = {m:{k for k,(_,_,a,b) in enumerate(sites) if b[m-15] not in (-1,a)}
                for m in range(15,68)}
        require([m for m in keep if not keep[m]]==solo, i)
        pairs = {(a,b) for a,b in combinations(keep,2)
                 if keep[a] and keep[b] and not keep[a]&keep[b]}
        require(pairs==set(product(left,right)), i)
        totals[bool(solo),bool(left)] += j-i
        out.append(dict(i=i,j=j,active=active,solo=solo,left=left,right=right,sites=sites))
    require(not details and len(out)==26 and totals=={
        (True,False):1062,(True,True):240,(False,True):360}, totals)
    return out


def build():
    template = (HERE/'covers.html.in').read_text()
    return template.replace('LOSSRECORDS',json.dumps(intervals(),separators=(',',':')))


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.parse_args().output.write_text(build())
