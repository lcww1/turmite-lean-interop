"""Check the parametric L^k R proof, both new exports, and independent walks."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from verify_frontier import HERE, SURVEY, check_axioms, run
from verify_twelve import ARCHIVE, REV


def audit():
    files = [HERE/(name+'.lean') for name in
             ('SingleRight','SingleRightExport','Corner/Reflection','Corner/Tail','Corner/Region')]
    for file in files+list((HERE/'SingleRight').glob('*.lean')):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     file.read_text()):
            raise ValueError('Unexpected dependency in '+str(file))
    names = []
    for prefix,items in {
        '': 'translation_on_tail repeat_eq repeat_observe',
        'Rectangle.': 'adjacent of_region region_matches of_region_cover corner_bound_projected',
        'Mirror.': 'rectangle_iff position_iff pose_iff event_iff turns_iff',
        'SingleRight.': (
            'lap laps reads_add lap_reads rounds_size trace_sound piece_size phase_word trace Op.sound sound replay enter during done counts prefix_covers box_covers exterior '
            'rectangle before fork join checkpoints events_iff poses_iff turns_iff positions_iff '
            'any_rectangle multiples position_lags pose_lags turn_lags event_lags region cover '
            'cover_blocks tight_cover at_entry rectangle_lags contains_panel primitive translates_iff repeats_iff '
            'slide histogram minimum agrees_iff alternative positive_test classify least_observation '
            'clocks reflected classified tight clocks_iff'),
    }.items():
        names.extend('AtlasFrontier.'+prefix+n for n in items.split())
    tests = ['open AtlasFrontier AtlasFrontier.SingleRight',
             'example : ¬ Clocks (rule 2) 2 id := mt (clocks_iff 2).mp (by decide)',
             'example : Clocks (rule 1000000) 1000000 id := clocks _ (by decide)',
             'example : safe K init (Op.r :: opening) = false := by decide +kernel',
             'example : safe K init [Op.spin (K.plus one)] = false := by decide +kernel']
    for k in (3,4,9,10,11,128):
        a,p = 24*k+6,16*k+4
        tests += [
            f'example : Classified (band {k}) TurmiteInterop.blank {a+1} {p} {k-1} true := '
            f'classified {k} (by decide)',
            f'example : Rectangle (rule {k}) {a+2} {p} (-2,-2) ⟨-2,-5,5,4⟩ := '
            f'(tight {k} (by decide) 0).1',
            f'example : ¬ Translation.Events (rule {k}) (-4,-4) {2*p} {a} := '
            f'fun h => (by decide : ¬ eventStart {k} ≤ {a}) '
            f'(((clocks {k} (by decide)).events _ _ _ (by decide)).mp h).1',
            f'example : ¬ ∃ W, Rectangle (rule {k}) {a+1} {p} (-2,-2) W := '
            f'fun h => (by decide : ¬ entry {k} ≤ {a+1}) '
            f'(((clocks {k} (by decide)).rectangles _ _ _ (by decide)).mp h).1']
    check_axioms(HERE,['SingleRight'],names,'\n'.join(tests))
    print('Checked',len(names),'declarations and',len(tests)-1,'Lean examples.')


def walk(k,steps,mirror=False,boards=False):
    """One physical move per iteration. Headings are north, east, south, west."""
    word = ('R'*k+'L') if mirror else ('L'*k+'R')
    x = y = h = 0
    tape = {}
    for _ in range(steps):
        c = tape.get((x,y),0)
        yield (x,y,h,c,word[c],tape.copy() if boards else None)
        h = (h+(1 if word[c]=='R' else -1))%4
        if c==k:
            del tape[x,y]
        else:
            tape[x,y] = c+1
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]


def piece(k,i):
    """Expand the three square runs and six single readings in GLR Lemma 2."""
    def turns(n,*phases):
        return [x+j for j in range(n) for x in phases]
    return (turns(k,0,0,0,0)+[k]+turns(k-i,i,0,0,0)+[k]+
            turns(k-i-1,i+1,i-1,i,0)+[k,k,k-i,k])


def exercise(k):
    a,p = 24*k+6,16*k+4
    e = a+2
    s = list(walk(k,e+5*p))
    for t,(x,y,h,c,r,_) in enumerate(walk(k,len(s),True)):
        if s[t][:5]!=(-x,y,(-h)%4,c,'L' if r=='R' else 'R'):
            raise ValueError(f'Mirror failed for k={k} at {t}')
    phases = piece(k,k-1)+piece(k,1)
    if len(phases)!=p or [a[3] for a in s[e+3:e+3+4*p]]!=4*phases:
        raise ValueError('Complementary phase strings disagree at '+str(k))
    for n in range(1,5):
        last = [-1]*4
        for t,((x,y,h,c,r,_),(u,v,g,d,b,_)) in enumerate(zip(s,s[p*n:])):
            pos = (u,v)==(x-2*n,y-2*n)
            for i,same in enumerate((pos,pos and g==h,b==r,pos and g==h and c==d)):
                if not same:
                    last[i] = t
        if last!=[a-1,a,a,a]:
            raise ValueError(f'Last failures for k={k}, multiple {n}: {last}')
        xs,ys = zip(*(row[:2] for row in s[e:e+p*n]))
        if (min(xs),max(xs),min(ys),max(ys))!=(-2*n,2,-3-2*n,-2):
            raise ValueError('Incorrect first hull')
    if s[e][:2]!=(2,-2) or s[e+p//2][:2]!=(-1,-5):
        raise ValueError('Half-period mismatch changed')
    want = {(i,j+i):m for i in range(2) for j,m in
            zip(range(-5,0),(k,2*k+2,2*k+2,2*k-1,k-1))}
    for t in (a,a+1,e,e+p//2):
        got = Counter((x%2,y-x+x%2) for x,y,*_ in s[t:t+p])
        if got!=want:
            raise ValueError('Wrong drift classes')
    return [f'{"L"*k}R']*2+list(map(str,(1,p,-2,-2,k-1,1,'flexible')))


def survey():
    with SURVEY.open() as f:
        rows = {r['rule']:r for r in csv.DictReader(f) if re.fullmatch(r'L{3,}R',r['rule'])}
    for k in range(3,129):
        expected = exercise(k)
        if expected[0] in rows and expected!=list(rows.pop(expected[0]).values()):
            raise ValueError('Survey disagrees with family at '+str(k))
    if rows:
        raise ValueError('Unhandled family spellings')
    out = run(HERE,'lake','env','lean','--run','SingleRightExport.lean',stdout=subprocess.PIPE)
    exported = list(csv.DictReader(StringIO(out.stdout)))
    if [list(r.values()) for r in exported]!=[exercise(k)+[str(24*k+7)] for k in (10,11)]:
        raise ValueError('Unexpected Lean export')
    print('Checked k = 3 through 128, both orientations, phase strings, four multiples, ten classes and both exports.')


def upstream(checkout):
    """Our new inputs to the original checker. Every start through E+p-1."""
    def pinned(path,digest):
        raw = subprocess.check_output(['git','-C',str(checkout),'show',REV+':'+ARCHIVE+path])
        if sha256(raw).hexdigest()!=digest:
            raise ValueError('Unrecognised upstream file '+path)
        return raw

    table = pinned('results/decide_all.csv',
                   'd8eff1e3c6a121441f6a64b46062673ca2ad4fa45f395a31e9160c3c9423ccb2')
    checker = pinned('scripts/decide.py',
                     'c3fd076900bf4229eb3213c41674a98a1141a5b9c449fc4c41cb3c44973f36a7')
    # verify_thirteen.DRIVER already compares every cell and the full pose at t+p.
    from verify_thirteen import DRIVER
    failures = Counter()
    with TemporaryDirectory(prefix='single-right-') as tmp:
        Path(tmp,'decide.py').write_bytes(checker)
        for k in range(3,12):
            w,p,e = 'R'*k+'L',16*k+4,24*k+8
            rows = [r for r in csv.DictReader(StringIO(table.decode())) if r['rule']==w]
            expected = [('pre',(e-2)//2,'False')]+[(str(n),e-2+n*p,'True') for n in (3,10,30,100,300)]
            if ([(r['K'],int(r['t']),r['ok']) for r in rows]!=expected or
                    any((int(r['P']),int(r['onset']),r['dx'],r['dy'],r['oracle'])!=
                        (p,e-2,'2','2','True') for r in rows) or
                    any(r['area']!='25' for r in rows[1:])):
                raise ValueError('Changed archived samples for '+w)
            states = [(x,-y,h,[(u,-v,c) for (u,v),c in tape.items()])
                      for x,y,h,_,_,tape in walk(k,e+2*p,True,True)]
            data = [[w,p,(2,2),t,states[t],states[t+p]] for t in range(e+p)]
            out = run(tmp,sys.executable,'-I','-B','-c',DRIVER,input=json.dumps(data),
                      stdout=subprocess.PIPE).stdout
            for t,line in zip(range(e+p),out.splitlines(),strict=True):
                r = json.loads(line)
                xs,ys = zip(*(s[:2] for s in states[t:t+p]))
                if ((r['t'],r['oracle'],r['ok'])!=(t,True,t>=e) or
                        r['W']!=[min(xs),max(xs),min(ys),max(ys)] or
                        (t==e and r['area']!=20) or (t==e-1 and r.get('clause')!='b')):
                    raise ValueError('Original checker disagrees '+line)
                failures[r.get('clause','accepted')] += 1
    print('Pinned checker matched',sum(failures.values()),'new starts.',dict(failures))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true',help='replay SingleRight and all imports')
    parser.add_argument('--mcnamara',type=Path,metavar='CHECKOUT',help='run the pinned archived checker')
    args = parser.parse_args()
    run(HERE,'lake','build','SingleRight')
    audit()
    survey()
    if args.mcnamara:
        upstream(args.mcnamara)
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','SingleRight')
