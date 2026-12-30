"""Audit the conditional gap laws. Simulation does not prove the entrance hypotheses."""
import argparse
import ast
import csv
from itertools import groupby
import re
from generate_gap_types import ALL_CASES, extract, opening
from generate_profiles import conflicts, hull, run as simulate
from verify_frontier import HERE, check_axioms, run

ROOT = HERE/'GapTypes'


def audit():
    if opening() != (ROOT/'Opening.lean').read_text():
        raise ValueError('Changed blank prefix')
    run(HERE, 'lake', 'build', 'GapTypes')
    names = ['separated', 'sharp_clock', 'divisibility', 'spectrum_of_entry',
             'Spectrum.lags', 'Spectrum.least', 'Spectrum.any', 'Spectrum.gaps',
             'Spectrum.last', 'Spectrum.query', 'Diagonal.reaches_iff',
             'Diagonal.Tail.powered', 'Diagonal.Tail.passes_iff', 'Diagonal.certified',
             'Diagonal.compile', 'Diagonal.Solver.all', 'Diagonal.Band.test_sound',
             'Diagonal.Band.sound', 'Diagonal.Solver.table',
             'Seven.Opening.from_blank', 'Seven.Opening.remaining']
    for key in ALL_CASES:
        names.extend(key+'.'+n for n in (
            'recorded', 'arrival_iff', 'primitive', 'evidence', 'spectrum',
            'schedule', 'gaps', 'any_lag' if key == 'Seven' else 'starts',
            'last_any' if key == 'Seven' else 'last', 'solver', 'multiples', 'late'))
    tests = """
open AtlasFrontier.LastFailure
open TurmiteInterop.Itinerary (scale)
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
example : Four.axis.query Four.marks Four.plan 310 2 4494 39 = true := by decide +kernel
example : Four.axis.query Four.marks Four.plan 310 2 4494 40 = false := by decide +kernel
example : Four.axis.query Four.marks Four.plan 310 2 4648 40 = true := by decide +kernel
example : Seven.axis.query Seven.marks Seven.plan 404 402 4082 3 = true := by decide +kernel
example : Seven.axis.query Seven.marks Seven.plan 404 402 4082 4 = false := by decide +kernel
example : Unequal.axis.query Unequal.marks Unequal.plan 928 1193 6436 1000000 = false :=
  by decide +kernel
example : Unequal.axis.query Unequal.marks Unequal.plan 928 1193 6437 1000000 = true :=
  by decide +kernel
-- The checker rejects a false claim that all m ≥ 8 share the gapless schedule.
example : Diagonal.Band.check ⟨8,0,[(0,4340)]⟩ Four.axis Four.marks Four.plan 310 2 17 =
    false := by decide +kernel
"""
    # Distinguish one successful lag from simultaneous success at every
    # admissible lag. The large multiplier chosen here witnesses necessity.
    for key,m,end in (('Unequal',4,6437),('Four',42,5268),('Seven',5,4440)):
        _,t,p,_,_ = ALL_CASES[key]
        tests += f"""
namespace AtlasFrontier.LastFailure.{key}
example (hit : Arrival {t}) (extra : Extra) (i : Nat) :
    (∀ m : Nat, 0 < m → Good band.word ({t}+i) ({p}*m) (scale band.drift m)) ↔
      {end} ≤ i := by
  constructor
  · intro h
    have := (late hit extra i {m} (by decide)).mp (h {m} (by decide))
    omega
  intro hi m hm
  rw [multiples hit extra i m hm]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  omega
end AtlasFrontier.LastFailure.{key}
"""
    check_axioms(HERE, ['GapTypes'], ['AtlasFrontier.LastFailure.'+n for n in names], tests)


def declaration(module, key):
    text = (ROOT/(module+'.lean')).read_text()
    return text.split('\nnamespace '+key+'\n')[1].split('\nend '+key+'\n')[0]


def inputs(key):
    """Read the proposed exterior field conditions and the multiplier intervals."""
    extra = declaration('Obstacles',key)
    axis = re.search(r'def axis : Diagonal := ⟨(.*?)⟩',extra)[1].split(',')
    sites = ast.literal_eval(extra.split('def marks : List Cell := ')[1].split('def Extra')[0])
    rows = []
    for lo,hi,points in re.findall(r'⟨(\d+),(\d+),(\[.*?\])⟩',declaration('Multiples',key)):
        if (not rows and int(lo)!=1) or (rows and int(lo)!=rows[-1][1]+1):
            raise ValueError('Inconsistent multiplier ranges')
        bad = ast.literal_eval(points)
        if (bad[0][0]!=0 or any(x>=y for x,y in bad)
                or any(y>=z for (_,y),(z,_) in zip(bad,bad[1:]))):
            raise ValueError('Noncanonical interval list')
        rows.append((int(lo),int(hi),bad))
    if rows[-1][1]!=0:
        raise ValueError('No final unbounded range')
    return axis,sites,rows


def direct(boxes, u, m, p, diff):
    """Use the full conflict set in the forward quadrant, with all four edges.
    This comparison does not use the mark list or the two-edge test.
    """
    pieces = []
    i = 0
    for n,(l,s,width,height) in boxes:
        bad = set()
        # A block of length m*p has the same lower edges and increases
        # both upper edges by (m-1)*u. A contact k translates ahead rules
        # out every earlier cycle congruent to k modulo m.
        for a,b in diff:
            first = max(0, (a-l-width)//u+2-m, (b-s-height)//u+2-m)
            last = min((a-l)//u,(b-s)//u)
            for k in range(first,last+1):
                bad.update(range(k,-1,-m))
        pieces.extend((i+k*p, i+n+k*p) for k in bad)
        i += n
    out = []
    for i,j in sorted(pieces):
        if out and i == out[-1][1]:
            out[-1] = out[-1][0],j
        else:
            out.append((i,j))
    return out


def numerical(key):
    w,t,p,dx,dy = ALL_CASES[key]
    axis,sites,rows = inputs(key)
    with (HERE/'gap-scan.csv').open() as stream:
        src, = [r for r in csv.DictReader(stream) if r['rule']==w]
    if tuple(int(src[n]) for n in ('T','p','dx','dy')) != (t,p,dx,dy):
        raise ValueError('Unexpected cohort row')
    raw = simulate(w,t,p)
    data = extract(key,raw)
    if key=='Seven':
        data = data.replace('generate_gap_types.py','generate_seven.py')
    folder = HERE/'LastFailure' if key=='Seven' else ROOT
    if data != (folder/(key+'Data.lean')).read_text():
        raise ValueError('Changed local entrance or profiles')
    path,start,pose,_,_ = raw
    x,y,h = pose
    u = abs(dx)
    sx,sy = dx//u,dy//u
    turns = (0,1,0,-1),(1,0,-1,0)
    predecessor = sx*(x-turns[0][h]),sy*(y-turns[1][h])
    oriented = [(a*sx,b*sy) for a,b in path]
    tr = [(a+j*u,b+j*u) for j in range(3) for a,b in oriented]
    wait = rows[0][2][0][1]
    left,bottom,_,_ = hull(tr[wait:wait+p])
    limit = max(a-b for a,b in oriented)
    signs = [str(dx>0).lower(),str(dy>0).lower()]
    if abs(dy)!=u or axis != signs+list(map(str,(u,left,bottom,limit)))+["false","0","0"]:
        raise ValueError('Unexpected orientation or quadrant')
    lx,ly,_,_ = hull(oriented)
    board0 = {(a*sx,b*sy):c for (a,b),c in start.items() if c and a*sx>=lx and b*sy>=ly}
    l,s,width,height = hull([predecessor]+tr[:2*p])

    def sweep(a,b):
        k = min((a-l)//u,(b-s)//u)
        return k>=0 and a-k*u<l+width and b-k*u<s+height

    Q = [(a,b) for a,b in board0 if a>=left and b>=bottom]
    if any(a-b<=limit and not sweep(a,b) for a,b in Q):
        raise ValueError('Missing active phases outside the sweep')
    unread = [(a,b) for a,b in Q if a-b>limit]
    boundary = []
    for a,b in sorted(unread,key=lambda z:(z[0],-z[1])):
        if not boundary or b>boundary[-1][1]:
            boundary.append((a,b))
    if sites != [(a*sx,b*sy) for a,b in boundary]:
        raise ValueError('Changed extremal mark list')
    boxes = [(len(list(g)),box) for box,g in groupby(hull(tr[i:i+p]) for i in range(p))]
    board = board0.copy()
    first = []
    for m in range(1,rows[-1][0]+2):
        for i,(a,b) in enumerate(path):
            if (x,y)!=(a+(m-1)*dx,b+(m-1)*dy):
                raise ValueError('Departure mismatch')
            z = x*sx,y*sy
            c = board.get(z,0)
            if m==1:
                first.append((c,h))
            elif first[i]!=(c,h):
                raise ValueError('Observation mismatch')
            board[z] = (c+1)%len(w)
            h = (h+(1 if w[c]=='R' else -1))%4
            x += turns[0][h]
            y += turns[1][h]
        if (x,y,h)!=(pose[0]+m*dx,pose[1]+m*dy,pose[2]):
            raise ValueError('Endpoint mismatch')
        diff = {(a,b) for a,b in conflicts(board0,board,m*u,m*u) if a>=lx and b>=ly}
        checked = direct(boxes,u,m,p,diff)
        claimed, = [r for lo,hi,r in rows if lo<=m and (hi==0 or m<=hi)]
        if checked!=claimed:
            raise ValueError((key,m,checked,claimed))
        if m==1:
            spans = ' '.join(f'{t+i}-{t+j-1}' for i,j in checked)
            if (src['failures'],int(src['gaps']),int(src['quadrant_conflicts'])) != (
                    spans,len(checked)-1,len(diff)):
                raise ValueError('Mismatch with the one-period scan')
    print(key, len(unread), 'unread marks reduced to',len(sites),
          'extremal sites, checked full conflicts through multiplier',m,flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='also replay the kernel')
    parser.add_argument('--numerical',action='store_true',
                        help='recompute the three entrance fields from blank outside Lean')
    args = parser.parse_args()
    audit()
    if args.numerical:
        for name in ALL_CASES:
            numerical(name)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','GapTypes')
