"""Compare shared witnesses with and without initial waits.

Offsets from observation onset are half open. The field and the interruption
survey are numerical evidence. See WAITS.md for the infinite tail argument.
"""
import argparse
from bisect import bisect_right
from collections import defaultdict
import csv
from dataclasses import dataclass
from io import StringIO
from pathlib import Path
from shutil import which
import subprocess
from tempfile import TemporaryDirectory

from scan_shared import HERE, project, read, require

TARGET = 'LRLRLRRLLRRRL'


def fields(source):
    for line in source:
        row = line.split()
        if row[0] == 'W':
            w = row[1]
            t,p,dx,dy,cycles,limit = map(int,row[2:])
            cells,boxes = {},{}
        elif row[0] == 'D':
            x,y,c = map(int,row[1:])
            require(0<c<len(w) and (x,y) not in cells,line)
            cells[x,y] = c
        elif row[0] == 'B':
            i,*b = map(int,row[1:])
            require(i not in boxes,line)
            boxes[i] = tuple(b)
        else:
            gaps = {}
            for record in row:
                m,*pairs = record.split(':')
                gaps[int(m)] = [tuple(map(int,r.split('-'))) for r in pairs]
            require(list(gaps)==list(range(1,limit+1)),w)
            yield Field(w,t,p,dx,dy,cycles,limit,cells,boxes,gaps)


@dataclass
class Field:
    word: str
    t: int
    p: int
    dx: int
    dy: int
    cycles: int
    limit: int
    cells: dict
    boxes: dict
    gaps: dict

    def __post_init__(self):
        self.u,self.v = abs(self.dx),abs(self.dy)
        self.cuts = sorted(self.boxes)
        require(self.cuts[0]==0 and self.cuts[-1]<self.p,self.word)
        self.first = {m:r[0][1] for m,r in self.gaps.items()}
        require(len(self.gaps[self.limit])==1,self.word)
        # Beyond the bound even the smallest base hull reaches every
        # defect ahead of its trailing edges in the original copy.
        # Check the hypotheses at every base cut, including the step
        # across the end of a period. All subsequent hulls translate.
        starts = [self.box(i) for i in self.cuts+[self.p]]
        for k,d in enumerate((self.u,self.v)):
            require(all(b[k+2]-b[k]>=max(0,d-1) for b in starts),self.word)
            require(all(a[k]<=b[k] and a[k+2]<=b[k+2] for a,b in zip(starts,starts[1:])),
                    self.word)
        require(all(x[0][0]==0 and all(a<b or a==b==0 for a,b in x) and
                    all(a[1]<b[0] for a,b in zip(x,x[1:])) and x[-1][1]<=self.cycles*self.p
                    for x in self.gaps.values()),self.word)
        thresholds = [self.limit]
        for k,d in enumerate((self.u,self.v)):
            if d:
                extent = max(z[k] for z in self.cells)-min(b[k] for b in self.boxes.values())
                thresholds.append(1+extent//d)
        self.bound = max(thresholds)

    def signed(self,z):
        x,y = z
        return (-x if self.dx<0 else x,-y if self.dy<0 else y)

    def box(self,i):
        k,t = divmod(i,self.p)
        a,b,c,d = self.boxes[self.cuts[bisect_right(self.cuts,t)-1]]
        return (a+k*self.u,b+k*self.v,c+k*self.u,d+k*self.v)

    def why(self,box,m,site):
        """An empty result denotes an unequal pair in a forward copy."""
        x,y = self.signed(site)
        a,b,c,d = box
        if x<a or y<b:
            return 'outside'
        # Use the last copy whose trailing edges have not passed the cell.
        k = min(n//step for n,step in ((x-a,self.u),(y-b,self.v)) if step)
        top = (k//m+1)*m-1
        if x>c+top*self.u or y>d+top*self.v:
            return 'outside'
        if self.cells.get((x,y),0) == self.cells.get((x+m*self.u,y+m*self.v),0):
            return 'equal'
        return ''

    def terminal(self,site):
        """Sufficient condition that every comparison strictly ahead agrees."""
        x,y = self.signed(site)
        return (x,y) in self.cells and all(
            (x+m*self.u,y+m*self.v) not in self.cells for m in range(1,self.bound+1))

    def explanation(self,i,ms,sites):
        # The right tail has only an initial delay. Testing its first
        # multiplier suffices, because later shifted times only increase.
        waits = [m for m,t in self.first.items() if i<t]
        def next_pass(m):
            return not any(a<=i+m*self.p<b for a,b in self.gaps[m])
        if not waits:
            return 'none waiting'
        if all(map(next_pass,waits)) and any(m<waits[0] and next_pass(m) for m in ms):
            return 'nested'
        if not sites:
            return 'empty'
        if ms[0]==1 and all(map(self.terminal,sites)):
            return 'terminal'
        return 'direct'

    def reject(self,i,site):
        box = self.box(i)
        for m in range(1,self.bound+1):
            if i<self.first[min(m,self.limit)]:
                why = self.why(box,m,site)
                if why:
                    return (m,why)
        return None


def encode(sites):
    return ' '.join(f'{x}:{y}' for x,y in sorted(sites))


def slices(f,changes):
    end = max(changes)
    events = set(changes)|set(f.first.values())
    events.update(i+t for i in range(0,end+1,f.p) for t in f.cuts)
    # Split also where the pass at S+mp changes truth value.
    events.update(t-m*f.p for m,runs in f.gaps.items() for pair in runs for t in pair
                  if 0<t-m*f.p<end)
    times = sorted(events|{end})
    active = defaultdict(set)
    for lo,stop in zip(times,times[1:]):
        for m,z,add in changes.get(lo,[]):
            require((z in active[m])!=add,(f.word,m,lo,z))
            if add:
                active[m].add(z)
            else:
                active[m].remove(z)
        ms = tuple(sorted(m for m,v in active.items() if v))
        expected = tuple(m for m,r in f.gaps.items() if any(a<=lo<b for a,b in r[1:]))
        require(ms==expected,(f.word,lo,ms,expected))
        if len(ms)<2:
            continue
        sites = set.intersection(*(active[m] for m in ms))
        for z in sites:
            require(all(not f.why(f.box(lo),m,z) for m in ms),(f.word,lo,z))
        killed = {z:f.reject(lo,z) for z in sites}
        survivors = {z for z,why in killed.items() if why is None}
        why = ' '.join(f'{x}:{y}:{n}:{reason}' for x,y in sorted(sites-survivors)
                       for n,reason in [killed[x,y]])
        method = f.explanation(lo,ms,sites)
        require(method=='direct' or sites==survivors,(f.word,lo,method))
        yield dict(rule=f.word,lo=lo,stop=stop,interrupted=' '.join(map(str,ms)),
                   count=len(ms),bound=f.bound,shared=encode(sites),
                   with_waits=encode(survivors),rejections=why,method=method)


def join(rows):
    merged = []
    for r in rows:
        if merged and merged[-1]['stop']==r['lo'] and all(
            merged[-1][k]==v for k,v in r.items() if k not in ('lo','stop')):
            merged[-1]['stop'] = r['stop']
        else:
            merged.append(r.copy())
    return merged


def check_parents(old,rows):
    """Recover every one of the 464 intervals and its original intersection statistics."""
    pos = 0
    for r in sorted(old,key=lambda x:(x['rule'],int(x['lo']))):
        t,end = int(r['lo']),int(r['stop'])
        sizes,empty,fixed = [],0,None
        while t<end:
            item = rows[pos]
            require(item['lo']==t and item['rule']==r['rule'] and item['stop']<=end
                    and item['interrupted']==r['multipliers'],(item,r))
            sites = set(item['shared'].split())
            sizes.append(len(sites))
            if not sites:
                empty += item['stop']-t
            fixed = sites if fixed is None else fixed & sites
            t = item['stop']
            pos += 1
        require((empty,min(sizes),max(sizes),fixed)==
                (int(r['no_common']),int(r['minimum_sites']),int(r['maximum_sites']),
                 set(r['fixed'].split())),r)
    require(pos==len(rows) and len(old)==464,'Parent intervals')


def measure(rows):
    words = defaultdict(list)
    for row in rows:
        words[row['rule']].append(row)
    for w in sorted(words):
        group = words[w]
        peak = max(r['count'] for r in group)
        def size(pred):
            return sum(r['stop']-r['lo'] for r in group if pred(r))
        peaks = [r for r in group if r['count']==peak]
        fixed = set.intersection(*(set(r['with_waits'].split()) for r in peaks))
        require(all(r['shared'] and r['shared']==r['with_waits'] and
                    r['method'] in ('nested','terminal') for r in peaks),w)
        yield dict(rule=w,peak=peak,overlap=size(lambda r: True),
                   none_before=size(lambda r:not r['shared']),
                   lost=size(lambda r:r['shared'] and not r['with_waits']),
                   fewer=size(lambda r:r['with_waits'] and r['shared']!=r['with_waits']),
                   peak_starts=size(lambda r:r['count']==peak),
                   nested=size(lambda r:r['method']=='nested'),
                   peak_nested=size(lambda r:r['count']==peak and r['method']=='nested'),
                   peak_terminal=size(lambda r:r['count']==peak and r['method']=='terminal'),
                   peak_fixed=' '.join(sorted(fixed)))


def scan(source):
    _,changes = project()
    old = list(read('shared-scan.csv'))
    words = {r['rule'] for r in old}
    earlier = {r['rule']:r for r in read('gap-blank.csv')}
    clock = {r['rule']:tuple(int(r[k]) for k in ('T','p','dx','dy')) for r in read('gap-scan.csv')}
    out = []
    for f in fields(source):
        w = f.word
        require(w in words and clock[w]==(f.t,f.p,f.dx,f.dy),w)
        words.remove(w)
        schedule = ' '.join(str(m)+''.join(f':{a}-{b}' for a,b in runs)
                            for m,runs in f.gaps.items() if m==1 or len(runs)>1)
        r = earlier[w]
        require((len(f.cells),f.cycles,f.limit,schedule)==
                (int(r['defects']),int(r['cycles']),int(r['limit']),r['schedules']),w)
        rows = join(slices(f,changes[w]))
        out.extend(rows)
    require(not words,words)
    out.sort(key=lambda r:(r['rule'],r['lo']))
    check_parents(old,out)
    report = list(measure(out))
    totals = dict(overlap=158224,none_before=7824,lost=2000,fewer=284,
                  peak_starts=35774,nested=145516,peak_nested=34140,peak_terminal=1634)
    for k,target in totals.items():
        require(sum(r[k] for r in report)==target,k)
        print(k,sum(r[k] for r in report),sum(r[k]>0 for r in report))
    require(len(report)==45 and sum(bool(r['peak_fixed']) for r in report)==28,'peak totals')
    print('fixed across all peaks',sum(bool(r['peak_fixed']) for r in report))
    return out,report


def write(rows):
    s = StringIO()
    writer = csv.DictWriter(s,fieldnames=list(rows[0]),lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
    return s.getvalue()


def compare_direct(source,proof,attempt):
    # Rebuild intervals from independently simulated first successes,
    # interrupted multipliers and the first rejecting lag for each site.
    records = []
    expected = list(fields(source))
    i = 0
    active = False
    for line in proof:
        if line.startswith('W '):
            require(not active and i<len(expected),line)
            active = True
            checked = 0
            f = expected[i]
            require(line.split()==['W',f.word],line)
            i+=1
        elif line.startswith('R '):
            _,m,*seen = line.split()
            checked += 1
            require(active and int(m)==checked<=f.bound,line)
            ref = [f'{a}-{b}' for a,b in f.gaps[min(checked,f.limit)] if a<b]
            require(seen==ref,(f.word,checked,seen,ref))
        elif line.startswith('F '):
            require(active and checked==f.bound,line)
            active = False
            require(list(map(int,line.split()[1:]))==
                    [f.first[min(k+1,f.limit)] for k in range(f.bound)],('first',f.word))
        else:
            require(active and line.startswith('S '),line)
            left,right = line.split(';')
            lo,stop,*ms = map(int,left.split()[1:])
            seen,kept,rejected = [],[],[]
            for triple in right.split():
                x,y,m = map(int,triple.split(':'))
                seen.append((x,y))
                if not m:
                    kept.append((x,y))
                else:
                    reason = 'outside' if m>0 else 'equal'
                    rejected.append(f'{x}:{y}:{abs(m)}:{reason}')
            records.append(dict(rule=f.word,lo=lo,stop=stop,interrupted=' '.join(map(str,ms)),
                                count=len(ms),bound=f.bound,shared=encode(seen),
                                with_waits=encode(kept),rejections=' '.join(rejected)))
    require(i==len(expected) and not active,'Missing direct comparisons')
    attempt = join({k:v for k,v in r.items() if k!='method'} for r in attempt)
    actual = sorted(join(records),key=lambda r:(r['rule'],r['lo']))
    for a,b in zip(actual,attempt):
        require(a==b,(a,b))
    require(actual==attempt,'Mismatching direct comparisons')
    print('Direct simulation matched',len(actual),'intervals and',
          sum(f.bound for f in expected),'complete finite schedules.')


def simulate(directory,name,inputs,*flags):
    binary = directory/name
    compiler = which('c++') or 'c++'
    subprocess.run([compiler,'-std=c++17','-O3','-Wall','-Wextra',
                    str(HERE/(name+'.cpp')),'-o',str(binary)],check=True)
    return subprocess.run([str(binary),*flags],input=inputs,check=True,
                          stdout=subprocess.PIPE,text=True).stdout


def verify(direct=False,save=False):
    words = {r['rule'] for r in read('shared-scan.csv')}
    cases = ''.join(' '.join(r[k] for k in ('rule','T','p','dx','dy'))+'\n'
                    for r in read('gap-scan.csv') if r['rule'] in words)
    with TemporaryDirectory() as tmp:
        raw = simulate(Path(tmp),'gap_blank',cases,'--field')
        rows,report = scan(StringIO(raw))
        if direct:
            tests = ''.join(f'{f.word} {f.t} {f.p} {f.dx} {f.dy} {f.bound} {f.cycles*f.p}\n'
                            for f in fields(StringIO(raw)))
            data = simulate(Path(tmp),'waits_direct',tests)
            compare_direct(StringIO(raw),StringIO(data),rows)
    for name,content in [('waits45.csv',report),('waits-intervals.csv',rows)]:
        path = HERE/name
        result = write(content).encode()
        if save:
            path.write_bytes(result)
        require(path.read_bytes()==result,path)
        print('Checked',name,len(content))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='replace both checked CSVs')
    parser.add_argument('--direct',action='store_true',help='also compare the actual physical boards')
    args = parser.parse_args()
    verify(args.direct,args.write)
