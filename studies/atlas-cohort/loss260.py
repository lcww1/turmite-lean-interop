"""Build a self-contained view of the checked loss windows using physical cells."""
import argparse
import json
from pathlib import Path
from scan_waits import HERE, read, require
from generate_loss260 import CASE

# The time slider crosses four further profile cuts. Keep the full tight
# rectangle on screen, even when only its right or bottom edge matters.
BOXES = [(0,-142,243,-132,250),(65,-142,243,-131,250),(94,-142,243,-131,251),
         (163,-142,243,-130,251),(167,-142,244,-130,251),(173,-142,245,-130,251),
         (200,-142,245,-130,252),(256,-141,245,-130,252),(262,-140,245,-130,252)]


def box(i,m):
    k,r = divmod(i,264)
    _,x,y,u,v = max(t for t in BOXES if t[0]<=r)
    return x+2*k,y+2*k,u+2*(k+m-1),v+2*(k+m-1)


def copies(i,m,x,y):
    a,b,c,d = box(i,m)
    return [j for j in range((y-b)//(2*m)+1)
            if a+2*j*m<=x<=c+2*j*m and b+2*j*m<=y<=d+2*j*m]


def payload():
    rows = []
    for r in read('waits-intervals.csv'):
        if r['rule']!=CASE[0] or not r['shared'] or r['with_waits']:
            continue
        lo,end = int(r['lo']),int(r['stop'])
        west,east = [],[]
        for record in r['rejections'].split():
            x,y,n,why = record.split(':')
            x,y,n = int(x),int(y),int(n)
            require(why in ('equal','outside'),record)
            (west if why=='equal' else east).append((x,y))
            for i in range(lo,end):
                require(n==(17 if i<965 else 19),record)
                require(copies(i,n,x,y)==([0] if why=='equal' else []),record)
                for m in (15,16):
                    require(copies(i,m,x,y)==([0] if why=='equal' else [1]),record)
        require(r['interrupted']=='15 16' and r['shared'].split()==[
            f'{x}:{y}' for x,y in west+east],r)
        rows.append(dict(lo=lo,end=end,west=west,east=east))
    require([i for r in rows for i in range(r['lo'],r['end'])]==list(range(959,1219)),'times')
    require([len(r['west']) for r in rows]==[2,1,2] and
            [len(r['east']) for r in rows]==[2,1,2],'witness counts')
    return dict(word=CASE[0],clock=CASE[1],rows=rows,boxes=BOXES)


def build():
    page = (HERE/'loss260.html.in').read_text()
    require(page.count('__DATA__')==1,'missing data slot')
    return page.replace('__DATA__',json.dumps(payload(),separators=(',',':')))


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.parse_args().output.write_text(build())
