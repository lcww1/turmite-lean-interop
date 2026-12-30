"""Check the LRLLRRL interrupted lag and the drift-line reconstruction."""
import argparse
from collections import Counter
from drift_lines import data, factor, read, verify
from verify_frontier import HERE, run, check_axioms


def proofs(fresh):
    run(HERE,'lake','build','Split168.LineStudy')
    names = []
    for prefix,symbols in [
        ('LastFailure','InCopy.slide Clash.span Diagonal.Tail.exact_patch'),
        ('LastFailure.Clash.Span','zero membership aligned forced missing predict fits restriction excluded linked'),
        ('LastFailure.LLRL','incoming outgoing together'),
        ('Short19.LRLLRRL','proved walk exterior solver multiples all schedule exact_schedule first '
          'common gaps pass_next located coverage patch discrepancies census start_five physical '
          'first_mark translated_mark second_mark aligned distinct ray')]:
        names.extend('AtlasFrontier.'+prefix+'.'+x for x in symbols.split())
    tests = """
namespace AtlasFrontier.Short19.LRLLRRL
open LastFailure
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
example : axis.inspect grid at192632 broad ⟨45,-41,7,34⟩ marks.tail = false := by decide +kernel
example : Diagonal.Contact.check ⟨5,183,227,(45,-27),3⟩ axis plan 168 5
    (grid.read at192632.board) = false := by decide +kernel
example : Diagonal.Contact.check ⟨5,351,396,(47,-29),1⟩ axis plan 168 5
    (grid.read at192632.board) = false := by decide +kernel
end AtlasFrontier.Short19.LRLLRRL
"""
    check_axioms(HERE,['Split168.LineStudy'],names,tests)
    if fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Split168.LineStudy')


def archive():
    lines,stats = verify()
    if (data(lines).encode()!=(HERE/'drift-lines.csv').read_bytes() or
        stats!=dict(sites=29262,lines=5933,multiple=3461,members=26790,adjacent=20789,
                    cross=33,longest=31,changed=3210,complete=95,wide=3173,
                    saturated=124,wide_saturated=19,linked=564,linked_long=557) or
        len({r['rule'] for r in lines})!=102 or len({(r['rule'],r['m']) for r in lines})!=460):
        raise ValueError(stats)
    # Inject wrong lengths, positions and copy depths into the second interval.
    rows = [r for r in read('opposite-runs.csv') if r['rule']=='LRLLRRL']
    info = {'LRLLRRL':(192632,168,2,-2)}
    a = next(r for r in rows if r['x']=='45' and r['y']=='-27')
    b = next(r for r in rows if r['x']=='47' and r['y']=='-29')
    for bad in [dict(b,stop='296'),dict(b,lo='250',stop='294'),dict(b,depth='1'),a]:
        try:
            list(factor([a,bad],info))
        except ValueError:
            continue
        raise ValueError(('Mutation accepted',bad))
    print(stats)


def independent():
    """Direct replay from blank. Compare every cell in the original rectangle
    through both interruptions. Completeness over later copies comes from Lean."""
    w,t,q = 'LRLLRRL',192632,840
    x=y=h=0
    tape,path,saved = {},[],{}
    for i in range(t+396+q):
        if i>=t:
            path.append((x,y))
            if 100<=i-t<=395 or q+100<=i-t<=q+395:
                saved[i-t] = tape.copy()
        a = tape.pop((x,y),0)
        if a+1<len(w):
            tape[x,y] = a+1
        h = (h+(1 if w[a]=='R' else -1))%4
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    sites = [r for r in read('opposite-runs.csv') if r['rule']==w]
    losses = Counter()
    terms = 0
    for i in range(100,396):
        xs,ys = zip(*path[i:i+q])
        a,b = saved[i],saved[i+q]
        got = {(x,y,a.get((x,y),0),b.get((x+10,y-10),0))
               for x in range(min(xs),max(xs)+1) for y in range(min(ys),max(ys)+1)
               if a.get((x,y),0)!=b.get((x+10,y-10),0)}
        wanted = {tuple(int(r[k]) for k in ('x','y','left','right')) for r in sites
                  if int(r['lo'])<=i-100<int(r['stop'])}
        if got!=wanted or bool(got)!=(177<=i<233 or 351<=i<395):
            raise ValueError((i,got,wanted))
        losses[len(got)]+=1
        terms+=len(got)
    if losses!={0:196,1:44,2:12,4:44} or terms!=244:
        raise ValueError(losses)
    print('LRLLRRL from blank, 296 starts at lag 840',losses)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true')
    args = parser.parse_args()
    archive()
    independent()
    proofs(args.fresh)
