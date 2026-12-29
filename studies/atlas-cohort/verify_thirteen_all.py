"""Check all-lag onsets, the northeast quadrant lemma and sharp interval bounds."""
import argparse
import re

from verify_frontier import HERE, check_axioms, run
from verify_pair_all import path, box
from verify_thirteen import Walk


def bounds(a,b,n):
    return (2+a//180+(a+98)//180, 6+2*n+(b+125)//180+(b+31)//180,
            -1+(a+151)//180+(a+57)//180, 6+2*n+(b+120)//180+(b+26)//180)


def test():
    """Every phase of four cycles, all five lags, and selected intervals."""
    ts = range(721)
    extra = range(5)
    points = path(Walk.word, 291+ts[-1]+180*(extra[-1]+1))[291:]
    count = 0
    for n in extra:
        p = 180*(n+1)
        for t in ts:
            xs = points[t:t+p]
            if box(xs)!=bounds(t,t,n):
                raise ValueError(f'Incorrect departure hull at {291+t}, lag {p}')
            x,u,y,v = box(xs)
            optimal = n==0 and (29<=t%180<=54 or 123<=t%180<=148)
            if ((u-x+1)*(v-y+1)==35)!=optimal:
                raise ValueError('Incorrect minimum area window')
            if all(2<=x<=6 and -1<=y<=6 for x,y in xs)!=(n==0 and t<=54):
                raise ValueError('Incorrect tight box lifetime')
        # The union over consecutive starts is one contiguous range of departures.
        edges = (0,28,29,54,55,59,60,81,82,122,123,148,149,153,154,179,180,359,720)
        for a in edges:
            for b in edges:
                if a<=b:
                    count += 1
                    if box(points[a:b+p])!=bounds(a,b,n):
                        raise ValueError(f'Incorrect shared box for offsets {a}..{b}, lag {p}')
    print('Matched',len(extra)*len(ts),'single starts and',count,'intervals on the direct walk.')


def audit():
    for file in ('Corner/Quadrant','Thirteen/Onsets','Thirteen/Geometry','Thirteen'):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     (HERE/(file+'.lean')).read_text()):
            raise ValueError('Unexpected dependency in '+file)
    names = ['AtlasFrontier.translation_on_tail']
    for prefix,items in {
        'Rectangle.': 'of_quadrant quadrant_matches of_cover corner_bound_projected',
        'Verified.'+Walk.word+'.': (
            'any_rectangle multiples position_lags pose_lags turn_lags event_lags rectangle_lags '
            'base clear edge_profile fits valid extrema exact_interval tight_iff '
            'unflagged four_onsets smallest area_floor optimal_area'),
    }.items():
        names.extend('AtlasFrontier.'+prefix+n for n in items.split())
    tests = ['open AtlasFrontier.Verified.'+Walk.word]
    for a,b,n in ((0,0,0),(0,54,0),(29,29,0),(0,179,0),(180,180,1),(81,720,4)):
        x,u,y,v = bounds(a,b,n)
        tests.append(f'example : hull {a} {b} {n} = ⟨{x},{y},{u-x+1},{v-y+1}⟩ := by rfl')
    check_axioms(HERE,['Thirteen'],names,'\n'.join(tests))
    print('Checked',len(names),'declarations and six literal hulls.')


if __name__=='__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--fresh',action='store_true',help='replay Thirteen and all its imports')
    args = cli.parse_args()
    test()
    run(HERE,'lake','build','Thirteen')
    audit()
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Thirteen')
