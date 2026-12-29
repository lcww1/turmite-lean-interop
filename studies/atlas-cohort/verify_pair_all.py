"""Check the corner lemma, unrestricted onsets and optimal shared rectangles."""
import argparse
from collections import Counter

from verify_frontier import HERE, check_axioms, run
from verify_pair259 import CASES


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


def test():
    """Compare two complete alignment cycles and every boundary of the initial box."""
    stops = 2*3198+1
    runs = [(path(c.word,259+stops+c.p),c.p) for c in CASES]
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


def audit():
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


if __name__=='__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--fresh',action='store_true',help='replay PairAll and all imports')
    args = cli.parse_args()
    test()
    run(HERE,'lake','build','PairAll')
    audit()
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','PairAll')
