"""Check the three onset examples without any Atlas data files."""
import argparse
import re
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'scripts'))
from audit import check_axioms, run

PAIR = [('LLLLLLRRRRR', 78), ('LLLLLLRLRLR', 82)]
THIRTEEN = 'LLLLLLRRRRLRL'


def audit_twelve():
    names = ['AtlasFrontier.onset_bound','AtlasFrontier.iterated_drift']
    names.extend('AtlasFrontier.Verified.LLLLLRRLLRLL.'+n for n in (
        'turns_iff','turn_lags','multiples','any_position','any_pose','any_turn',
        'any_event','any_rectangle','four_onsets_any_lag','valid_read','northeast','fixed_box'))
    check_axioms(HERE,['TwelveAll'],names)

def span(a,b):
    """Inclusive endpoints for starts from 259+a through 259+b."""
    return 2+a//82, 5+(b+27)//78, -1+(a+49)//82, 5+(b+22)//78


def path(word,limit):
    """Direct blank replay, using unreduced counts and a heading vector."""
    x = y = dx = 0
    dy = 1
    counts = Counter()
    out = []
    for _ in range(limit):
        z = x,y
        out.append(z)
        right = word[counts[z] % len(word)]=='R'
        counts[z] += 1
        dx,dy = (dy,-dx) if right else (-dy,dx)
        x,y = x+dx,y+dy
    return out


def box(points):
    xs,ys = zip(*points)
    return min(xs),max(xs),min(ys),max(ys)


def test_pair():
    """Compare two complete alignment cycles and every boundary of the initial box."""
    stops = 2*3198+1
    runs = [(path(w,259+stops+p),p) for w,p in PAIR]
    for i in range(stops):
        t = 259+i
        pts = [z for walk,p in runs for z in walk[t:t+p]]
        if box(pts)!=span(i,i):
            raise ValueError('Wrong shared hull at '+str(t))
        if all(2<=x<=5 and -1<=y<=5 for x,y in pts)!=(i<=50):
            raise ValueError('Wrong initial-panel horizon')
    edges = (0,1,32,33,50,51,55,56,77,78,81,82,3197,3198,3199,6396)
    for a in edges:
        for b in edges:
            if a<=b and box([z for walk,p in runs for z in walk[259+a:259+b+p]])!=span(a,b):
                raise ValueError(f'Wrong interval hull for {a}..{b}')
    print('Checked 6,397 single starts and 136 intervals using departure sets from blank.')


def audit_pair():
    names = []
    for prefix,items in {
        '': 'onset_bound iterated_drift any_lag_iff any_position_iff any_pose_iff any_event_iff any_turn_iff',
        'TurnGeometry.': 'turns_iff_pose divides turn_periods',
        'Rectangle.': 'forced_corner same_displacement conflict_at_multiple corner_bound_of_cover projected_lower corner_bound_projected unit_lower corner_bound crop',
        'Pair.': ('short_times long_times pair_times turn_lags three_conflicts fast_edges slow_edges contains_fast contains_slow '
                  'extrema exact_interval smallest diverges synchronized tight_iff'),
    }.items():
        names.extend('AtlasFrontier.'+prefix+n for n in items.split())
    check_axioms(HERE,['PairAll'],names)
    print('Checked dependencies of',len(names),'declarations.')

def bounds(a,b,n):
    return (2+a//180+(a+98)//180, 6+2*n+(b+125)//180+(b+31)//180,
            -1+(a+151)//180+(a+57)//180, 6+2*n+(b+120)//180+(b+26)//180)


def test_thirteen():
    """Every phase of four cycles, all five lags, and selected intervals."""
    ts = range(721)
    extra = range(5)
    points = path(THIRTEEN, 291+ts[-1]+180*(extra[-1]+1))[291:]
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


def audit_thirteen():
    for file in ('Corner/Quadrant','Thirteen/Onsets','Thirteen/Geometry','Thirteen'):
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     (HERE/(file+'.lean')).read_text()):
            raise ValueError('Unexpected dependency in '+file)
    names = ['AtlasFrontier.translation_on_tail']
    for prefix,items in {
        'Rectangle.': 'of_quadrant quadrant_matches of_cover corner_bound_projected',
        'Verified.'+THIRTEEN+'.': (
            'any_rectangle multiples position_lags pose_lags turn_lags event_lags rectangle_lags '
            'base clear edge_profile fits valid extrema exact_interval tight_iff '
            'unflagged four_onsets smallest area_floor optimal_area'),
    }.items():
        names.extend('AtlasFrontier.'+prefix+n for n in items.split())
    tests = ['open AtlasFrontier.Verified.'+THIRTEEN]
    for a,b,n in ((0,0,0),(0,54,0),(29,29,0),(0,179,0),(180,180,1),(81,720,4)):
        x,u,y,v = bounds(a,b,n)
        tests.append(f'example : hull {a} {b} {n} = ⟨{x},{y},{u-x+1},{v-y+1}⟩ := by rfl')
    check_axioms(HERE,['Thirteen'],names,'\n'.join(tests))
    print('Checked',len(names),'declarations and six literal hulls.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true')
    args = parser.parse_args()
    run(HERE, 'lake', 'build')
    test_pair()
    test_thirteen()
    audit_twelve()
    audit_pair()
    audit_thirteen()
    check_axioms(HERE, ['Thirteen'], [
        'AtlasFrontier.Verified.' + THIRTEEN + '.Exit.' + name
        for name in ('archived', 'archived_dimensions', 'mirrored', 'census')])
    opts = ['--fresh'] if args.fresh else []
    run(HERE, 'lake', 'env', 'leanchecker', '--verbose', *opts, 'Onsets')
