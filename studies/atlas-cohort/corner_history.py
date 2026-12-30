"""Compare the historical and visible Pareto frontiers in the two long walks."""
import argparse
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
SWITCH = 'LLLRLLRRLLLLRRR'
CONTROL = 'LLRRRRLRRLRLRLRR'
TIMES = {
    SWITCH:[4194304,8388608,61587456,62357120,62357128,62357129,62357130,62357132,62357133,62357134,62357192],
    CONTROL:[102367232,102375435,102375644,102375906,102375907],
}


def boundary(points):
    """Return the vertical extent at each x, and the four Pareto frontiers."""
    columns = {}
    for x,y in points:
        if x not in columns:
            columns[x] = [y,y]
        elif y<columns[x][0]:
            columns[x][0] = y
        elif y>columns[x][1]:
            columns[x][1] = y
    rows = [[x,*columns[x]] for x in sorted(columns)]
    def extreme(east,north):
        best = None
        for row in reversed(rows) if east else rows:
            y = row[2 if north else 1]
            if best is None or (y>best if north else y<best):
                best = y
                yield [row[0],y]
    return rows,[list(extreme(e,n)) for e in (False,True) for n in (False,True)]


def frame(w,t,visits,x,y,h):
    length = len(w)
    endpoints = {(0,0),(x,y)}
    centre = (543,302) if w==SWITCH else (-305,-191)
    def visible():
        yield from endpoints
        for z,n in visits.items():
            if n%length:
                yield z
    def history():
        yield from endpoints
        yield from visits
    columns,front = boundary(history())
    marked,recovered = boundary(visible())
    if recovered!=front:
        raise ValueError(('Different frontiers',w,t))
    tile = [[visits.get((a,b),0) for a in range(centre[0]-9,centre[0]+10)]
            for b in range(centre[1]+9,centre[1]-10,-1)]
    return dict(t=t,pose=[x,y,h],departures=len(visits),
                nonzero=sum(n%length!=0 for n in visits.values()),bounds=columns,
                support=marked,front=front,centre=centre,tile=tile)


def simulate(w):
    x=y=h=0
    visits = {}
    times = set(TIMES[w])
    result = []
    length = len(w)
    for t in range(max(times)+1):
        if t in times:
            f = frame(w,t,visits,x,y,h)
            print(w,t,f['pose'],f['departures'],f['nonzero'],list(map(len,f['front'])),flush=True)
            result.append(f)
        n = visits.get((x,y),0)
        visits[x,y] = n+1
        h = (h+(1 if w[n%length]=='R' else -1))%4
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    return result


def encode(obj):
    return json.dumps(obj,separators=(',',':'))+'\n'


def build():
    raw = (HERE/'corner-history.json').read_text(encoding='utf-8')
    data = json.loads(raw)
    if {w:[f['t'] for f in a] for w,a in data.items()}!=TIMES or list(data)!=list(TIMES):
        raise ValueError('Unexpected snapshot series')
    for row in data.values():
        for f in row:
            for k in ('bounds','support'):
                pts = ((x,y) for x,a,b in f[k] for y in (a,b))
                if boundary(pts)!=(f[k],f['front']):
                    raise ValueError(f['t'])
    template = (HERE/'corner_history.html.in').read_text(encoding='utf-8')
    return template.replace('@@HISTORY@@',encode(data).strip().replace('<',r'\u003c'))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true',help='replay both paths from blank')
    parser.add_argument('--html',type=Path,help='write an offline interactive viewer')
    args = parser.parse_args()
    if args.check:
        raw = encode({w:simulate(w) for w in TIMES})
        if raw.encode('utf-8')!=(HERE/'corner-history.json').read_bytes():
            raise ValueError('Snapshot data differ')
    html = build()
    if args.html:
        with args.html.open('x',encoding='utf-8') as out:
            out.write(html)
    print('Compared both records in four directions at 16 times.')
