"""Classify illustrated Atlas paths. See README.md for scope, method and attribution."""
from collections import Counter, defaultdict
from pathlib import Path
from zipfile import ZipFile
import csv
import json
import subprocess
import sys
import tempfile

REV = '538579ebb13f1449365c057ee58bd7f2aa61fea6'
DELTAS = [(0, 1), (1, 0), (0, -1), (-1, 0)]


def require(ok, what):
    if not ok:
        raise ValueError(what)


def primitive(w):
    return (w+w).find(w, 1) == len(w)


def first_alternative(w, m):
    """Any rotation agreeing on min(m,n) letters agrees through m visits."""
    return next((a for a in range(1, len(w))
                 if (w+w)[a:a+min(len(w), m)] == w[:m]), None)


def parse_trace(path, w, p, dx, dy):
    groups = defaultdict(list)
    headings = bytearray()
    with path.open() as source:
        rows = csv.reader(source)
        require(next(rows) == ['phase','x','y','incoming_heading','read'], w)
        for k, row in enumerate(rows):
            i, x, y, h, a = map(int, row)
            require(i == k and 0 <= a < len(w) and 0 <= h < 4, (w, i))
            if not i:
                start = x, y, h
            else:
                require((x,y,h) == expected, (w, i, 'step'))
            headings.append(h)
            after = (h + (1 if w[a] == 'R' else -1)) % 4
            mx, my = DELTAS[after]
            expected = x+mx, y+my, after
            # Quotient by Z times the literal drift, never its primitive direction.
            m = x // dx if dx else y // dy
            groups[x-m*dx, y-m*dy].append((-m, i, a))
    require(len(headings) == p and primitive(headings), (w, 'period'))
    require(expected == (start[0]+dx, start[1]+dy, start[2]), (w, 'join'))
    used = set()
    for g in groups.values():
        for rank, (_, i, a) in enumerate(sorted(g)):
            require(a == rank % len(w), (w, i, 'visit rank'))
            used.add(a)
    # Independent keys and local tests. A determinant alone drops the
    # residue when the drift is not primitive. Retain both coordinate residues.
    direct = defaultdict(set)
    counts = Counter()
    with path.open() as source:
        rows = csv.reader(source)
        next(rows)
        for row in rows:
            _, x, y, _, a = map(int, row)
            key = (x*dy-y*dx, x % abs(dx) if dx else y % abs(dy))
            direct[key].add(a)
            counts[key] += 1
    lo = min(map(len, groups.values()))
    require(sorted(counts.values()) == sorted(map(len, groups.values())), (w,'groups'))
    return lo, max(map(len, groups.values())), used, set(map(frozenset, direct.values()))


def long_trace(data, w, p, dx, dy, exe):
    folder = {15:'fifteen', 16:'sixteen'}[len(w)]
    with ZipFile(data/folder/'evidence.zip') as z:
        word, *nums = z.read(w+'/meta.txt').decode().split()
        fields = list(map(int, nums))
        require(word == w and fields[:3] == [p,dx,dy] and len(fields)==14, w)
        reads = z.read(w+'/reads.bin')
        require(len(reads) == p + fields[5] - fields[3] + 1, w)
    block = reads[-p:]
    result = subprocess.run([str(exe), w, str(p), str(dx), str(dy), *map(str,fields[10:13])],
                            input=block, stdout=subprocess.PIPE, check=True)
    lo, hi, j = map(int, result.stdout.split())
    # Independently confirm a phase-zero singleton for each long block.
    # A second walk uses an origin at the given phase of the cycle, without
    # sorting. A wrap adds exactly one drift, so membership is unchanged.
    require(lo == 1 and block[j] == 0 and dx != 0 and w[:2]=='LL', w)
    turns = block.translate(bytes.maketrans(bytes(range(len(w))),
                                            bytes(1 if c=='R' else 3 for c in w)))
    count = 0
    modulus = abs(dx)
    h = fields[12]
    x = y = 0
    for turn in turns[:j]:
        h = (h+turn)&3
        a,b = DELTAS[h]
        x += a
        y += b
    line, residue = x*dy-y*dx, x%modulus
    x = y = 0
    h = fields[12]
    for turn in turns:
        if x*dy-y*dx == line and x%modulus == residue:
            count += 1
        h = (h+turn)&3
        a,b = DELTAS[h]
        x += a
        y += b
    require(count == 1 and (x,y,h)==(dx,dy,fields[12]), (w,'singleton'))
    return lo, hi, set(block), {frozenset({0})}


def run(repo, out):
    rev = subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'], text=True).strip()
    require(rev == REV, 'Use the documented Atlas revision')
    data = repo/'data'
    require(not subprocess.check_output(['git','-C',str(repo),'status','--porcelain','--',
        'data/highways.csv','data/traces','data/fifteen/evidence.zip','data/sixteen/evidence.zip']),
        'Local changes to survey inputs')
    with (data/'highways.csv').open() as src:
        rows = list(csv.DictReader(src))
    require(len(rows) == len({r['rule'] for r in rows}) == 4880, 'Unexpected inventory')
    cache, results = {}, []
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp)/'long'
        for row in rows:
            w, key = row['rule'], row['trace_rule']
            p, dx, dy = (int(row[f]) for f in ['least_period','dx','dy'])
            require(p > 0 and (dx or dy) and set(w)=={'L','R'}, w)
            if key not in cache:
                path = data/'traces'/(key+'.csv')
                if path.exists():
                    summary = parse_trace(path, key, p, dx, dy)
                else:
                    if not exe.exists():
                        subprocess.run(['c++','-std=c++17','-O3',str(Path(__file__).with_name('long.cpp')),
                                        '-o',str(exe)],check=True)
                    summary = long_trace(data, key, p, dx, dy, exe)
                cache[key] = p, dx, dy, summary
            pp, a, b, (m, hi, used, direct) = cache[key]
            require((pp,a,b) == (p,dx,dy), (w,key))
            require(all(i < len(w) and key[i] == w[i] for i in used), (w,'prefix'))
            # In a longer literal word a wrap of the reference alphabet
            # would give different ranks.
            require(len(w) == len(key) or hi <= min(len(w),len(key)), (w,key,'wrap'))
            alt = first_alternative(w, m)
            # Try offsets on each CSV group's reads. For a packed trace the
            # verified singleton alone suffices to establish the first offset.
            other = next((j for j in range(1,len(w)) if any(
                all(w[(a+j)%len(w)]==w[a] for a in reads) for reads in direct)),None)
            require(other == alt, (w,'direct turn test'))
            results.append(dict(rule=w,trace=key,primitive=int(primitive(w)),period=p,
                                dx=dx,dy=dy,min_visits=m,alternative=alt or '',
                                outcome='flexible' if alt else 'rigid'))
    require(len(cache)==1808,'Wrong trace count')
    selected = [r for r in results if r['primitive']]
    print(json.dumps({name:dict(Counter(r['outcome'] for r in cohort)) for name,cohort in
        [('all',results),('primitive',selected),('primitive_self', [r for r in selected if r['rule']==r['trace']])]},indent=2))
    with out.open('w',newline='') as dest:
        writer=csv.DictWriter(dest,fieldnames=results[0].keys(),lineterminator='\n')
        writer.writeheader()
        writer.writerows(results)


if __name__=='__main__':
    run(Path(sys.argv[1]),Path(sys.argv[2]))
