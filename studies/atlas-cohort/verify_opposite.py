"""Verify the two blank examples, the conditional switch and the finite survey."""
import argparse
from collections import Counter, defaultdict
import csv
from pathlib import Path
import subprocess
import tempfile

from generate_profiles import run as replay, hull
from generate_switch import CASE, generate
from verify_frontier import HERE, run, check_axioms
from verify_gap_blank import numerical, schedule
from verify_gaps import decider
from verify_marked196 import expand, previous, exports

NORTH, SOUTH = "LLLLLRRRLLL", "LLRLRRLLLLLLRL"
CASES = [(NORTH,143356,136,-2,2), (SOUTH,165334,260,-2,2), CASE]


def rows(name):
    with (HERE/name).open() as source:
        return list(csv.DictReader(source))


def check(fresh):
    run(HERE, "lake", "build", "Opposite")
    names = []
    for w in (NORTH,SOUTH):
        names.extend("Short18."+w+"."+s for s in
                     "proved walk exterior solver multiples all schedule exact_schedule first "
                     "gaps common stabilizes pass_next located coverage discrepancies".split())
    for prefix, symbols in [
        ("Short18."+NORTH, "window3 window4 corner_shift paired_marks paired_gaps"),
        ("Short18."+SOUTH, "window15"),
        ("LastFailure.Clash", "frozen transfer free cutoff convex short distance single_copy decreases first_cycle runs classify"),
        ("LastFailure.LLRL", "pairs corner_visibility corners_miss"),
        ("LastFailure.Diagonal.Tail", "tip_iff partners no_later blank_ahead clash_iff sole_corner offset offset_blocker convex"),
        ("LastFailure.Diagonal.TwoSides", "powered passes_iff on_side physical"),
        ("LastFailure.Switch.Approach","size replayed enter"),
        ("LastFailure.Switch", "recorded schedule spectrum excludes includes sides north_checked south_checked "
         "both multiples all any_lag common gaps corners_checked coverage northeast southwest exact_patch census"),
        ("Opposite", "northeast southwest no_drift_selector"),
        ("Opposite.SameRule", "primitive north_only south_only switches")]:
        names.extend(prefix+"."+s for s in symbols.split())
    tests = """
namespace AtlasFrontier
open LastFailure
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
namespace Short18.LLLLLRRRLLL
example : axis.inspect grid at143356 broad ⟨-34,2,6,36⟩ marks.tail = false := by decide +kernel
example : Diagonal.Band.check ⟨3,3,[(0,49)]⟩ axis marks plan 136 49 3 = false := by decide +kernel
example : Diagonal.Contact.check ⟨4,297,321,(-32,16),1⟩ axis plan 136 3
    (grid.read at143356.board) = false := by decide +kernel
end Short18.LLLLLRRRLLL
namespace Short18.LLRLRRLLLLLLRL
example : axis.inspect grid at165334 broad ⟨-67,65,68,13⟩ marks.tail = false := by decide +kernel
example : Diagonal.Contact.check ⟨15,470,516,(-42,66),1⟩ axis plan 260 2
    (grid.read at165334.board) = false := by decide +kernel
end Short18.LLRLRRLLLLLLRL
namespace LastFailure.Switch
example : Checked upper ⟨1,8,39,(542,302),2⟩ = false := by decide +kernel
example : Checked lower ⟨5,355,357,(542,283),2⟩ = false := by decide +kernel
example : Diagonal.Band.check ⟨4,4,[(0,0),(273,357)]⟩ lower [] plan 124 0 3 = false := by decide +kernel
end LastFailure.Switch
end AtlasFrontier
"""
    check_axioms(HERE,["Opposite"],["AtlasFrontier."+s for s in names],tests)
    exports("Opposite",[(name,name.lower()) for name in ("Contacts","Geometry","North","South")])
    if fresh:
        run(HERE,"lake","env","leanchecker","--fresh","--verbose","Opposite")


def archived(schedules, checkout):
    tests, count = [], 0
    for w,t,p,dx,dy in CASES[:2]:
        for m in range(1,19):
            spans = schedules[w][m]
            starts = {u+j for a,b in spans for u in (a,b) for j in (-1,0)}
            for a,b in spans[1:]:
                starts.update(range(a,b))
            trials = [(t+i,i>=0 and not any(a<=i<b for a,b in spans)) for i in sorted(starts)]
            tests.append(f"test({w!r},{p*m},{(dx*m,dy*m)!r},{trials!r},(1,-1))")
            count += 2*len(trials)
    for m,a,b in ((2,799,1161),(9,1183,1799)):
        trials = [(256241+i, i<a or b<=i) for i in range(a-1,b+1)]
        tests.append(f"test('LLRL',{384*m},{(4*m,4*m)!r},{trials!r},(1,-1))")
        count += 2*len(trials)
    decider(checkout, "\n".join(tests))
    print(count,"archived checker comparisons including reflections")


def recover(scan,table):
    """Rebuild the gap union and multiplicities from the site intervals."""
    changes, sites = defaultdict(Counter), set()
    passing = {(r["rule"],m):spans[0][1] for r in rows("gap-blank.csv")
               for m,spans in schedule(r["schedules"]).items()}
    repeat = windows = 0
    for r in rows("opposite-runs.csv"):
        w = r["rule"]
        m,a,x,y,l,h,lo,stop,j = (int(r[k]) for k in
                                  ("m","first","x","y","left","right","lo","stop","depth"))
        q = int(scan[w]["p"])*m
        if ((w,m,x,y) in sites or a!=passing[w,m] or not 0<lo<stop<=q or not 0<=j<=6
                or l==h or min(l,h)<0 or max(l,h)>=len(w)):
            raise ValueError(r)
        sites.add((w,m,x,y))
        repeat += j>0
        windows += j+1
        for n in range(j+1):
            changes[w,m][a+lo+q*n] += 1
            changes[w,m][a+stop+q*n] -= 1
    intervals = {}
    for (w,m),delta in changes.items():
        count = pairs = prev = 0
        for i in sorted(delta):
            pairs += count*(i-prev)
            if not count:
                start = i
            count += delta[i]
            if not count:
                intervals[w,m,start,i] = pairs
                pairs = 0
            prev = i
        if count:
            raise ValueError((w,m,"unclosed interval"))
    if intervals!={(r["rule"],int(r["m"]),int(r["lo"]),int(r["stop"])):int(r["pairs"])
                   for r in table} or (len(changes),len(sites),repeat,windows)!=(460,29262,733,30202):
        raise ValueError("Wrong site multiplicities")
    print(len(sites),"sites by word and lag,",repeat,"repeating,",windows,"intervals")


def sweep():
    scan = {r["rule"]: r for r in rows("gap-scan.csv")}
    roster, prefix, wanted = [], 0, []
    for r in rows("gap-blank.csv"):
        w = r["rule"]
        spans = [(m,v[0][1],a,b) for m,v in schedule(r["schedules"]).items() for a,b in v[1:]]
        if spans:
            prefix += int(scan[w]["T"])
            wanted.extend((w,m,a,b) for m,_,a,b in spans)
            roster.append(" ".join(map(str, [w,*(scan[w][k] for k in ["T","p","dx","dy"]),
                                             len(spans),*(v for s in spans for v in s)])))
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/"sweep"
        subprocess.run(["c++","-std=c++17","-O3","-Wall","-Wextra","-pedantic",
                        HERE/"corner_sweep.cpp","-o",exe],check=True)
        sites = Path(d)/"runs.csv"
        data = subprocess.check_output([exe,sites],input=("\n".join(roster)+"\n").encode())
        if sites.read_bytes()!=(HERE/"opposite-runs.csv").read_bytes():
            raise ValueError("Changed physical site intervals")
    if data!=(HERE/"opposite-scan.csv").read_bytes():
        raise ValueError("Changed finite survey")
    table = rows("opposite-scan.csv")
    if wanted!=[(r["rule"],int(r["m"]),int(r["lo"]),int(r["stop"])) for r in table]:
        raise ValueError("Gap roster")
    recover(scan,table)
    tips, sides = defaultdict(set), defaultdict(set)
    counts = Counter()
    for r in table:
        n = int(r["stop"])-int(r["lo"])
        for a in "xy":
            if int(r[a+"_tip"]):
                tips[r["rule"]].add(r[a+"_corner"])
            if int(r[a+"_side"]):
                sides[r["rule"]].add(r[a+"_corner"])
        for key in ("pairs","with_copies","either_tip","inside_strip","incoming","both_nonzero"):
            counts[key] += int(r[key])
        counts.update(total=n, full=int(r["either_tip"])==n, some=int(r["either_tip"])>0)
    for found in (tips,sides):
        if {w:s for w,s in found.items() if len(s)>1}!={CASE[0]:{"NE","SW"}}:
            raise ValueError(found)
    primitive = sum(w not in (w+w)[1:-1] for w in tips)
    if (prefix,len(roster),primitive,len(table),max(int(r["max_copy"]) for r in table)) != (
            2519400541,102,96,762,6) or counts!=Counter(pairs=47389600,with_copies=47389600,
            total=745268,full=562,some=762,either_tip=546690,inside_strip=376,incoming=57524,both_nonzero=5928):
        raise ValueError((prefix,primitive,counts))
    print(len(roster),"surveyed words,",prefix,"prefix steps,",counts)


def approach(w,t,length):
    """Retain every visited key, even when the phase returns to zero."""
    path,board,pose,after,dest = replay(w,t-72,length+72)
    if pose!=(542,306,2) or any(x>=543 and y<=302 for x,y in board):
        raise ValueError("Changed approach pose or earlier departure in the guarded sector")
    sites = {(x,y) for x in range(537,544) for y in range(283,304)} | set(path[:72])
    if len(sites)!=174 or any(not (536<=x<=543 and 283<=y<=308) for x,y in sites):
        raise ValueError("Changed approach mask")
    if [i for i,(x,y) in enumerate(path[:72]) if x>=543 and y<=302]!=[9,13]:
        raise ValueError("Changed first visits to the sector")
    mask = sum(1<<(x-536+8*(y-283)) for x,y in sites)
    code = sum(board.get((x,y),0)<<(8*(x-536+8*(y-283))) for x,y in sites)
    expected = [f"def box : Zone := ⟨⟨536,283,8,26⟩,0x{mask:x},band.word,(0,0)⟩",
                f"def initial : Packed := ⟨(542,306),.south,0x{code:x}⟩"]
    lines = (HERE/"Opposite/Approach.lean").read_text().splitlines()
    if any(s not in lines for s in expected):
        raise ValueError("Changed local approach data")
    x,y,h = pose
    for z in path[:72]:
        if z!=(x,y):
            raise ValueError("Wrong departure")
        c = board.get(z,0)
        board[z] = (c+1)%len(w)
        h = (h+(1 if w[c]=="R" else -1))%4
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    print("Switch, 72 moves from 154 sampled phases and the guarded quadrant")
    return path[72:],board,(x,y,h),after,dest


def patches(case):
    """From a fresh path, intersect physical unequal pairs with every relevant copy."""
    w,t,p,dx,dy = case
    contacts = [r for r in rows("opposite-contacts.csv") if r["rule"]==w]
    boxes = [r for r in rows("opposite-geometry.csv") if r["rule"]==w]
    walk = approach if case==CASE else replay
    path,start,pose,_,_ = walk(w,t,max(int(r["m"])*p+int(r["stop"]) for r in contacts))
    if case==CASE:
        if pose!=(538,302,2) or not start[544,303] or any(c for (x,y),c in start.items()
                if x>=543 and y<=302 and (x>543 or y<283)):
            raise ValueError("Changed edge of the proposed entrance")
    if [hull(path[i:i+p]) for i in range(p)] != [
            tuple(int(r[k]) for k in ("west","south","width","height")) for r in boxes
            for _ in range(int(r["lo"]),int(r["stop"]))]:
        raise ValueError("Changed departure profiles")
    n, cells = 0,0
    west0,south0,bw,bh = hull(path[:p])
    # All relevant sites are in this quadrant. Retain zeros implicitly.
    def needed(x,y):
        return (x>=west0 if dx>0 else x<west0+bw) and (y>=south0 if dy>0 else y<south0+bh)
    for m in sorted({int(r["m"]) for r in contacts}):
        q,u,v = p*m,dx*m,dy*m
        a = {z:c for z,c in start.items() if c and needed(*z)}
        b = a.copy()
        for z in path[:q]:
            b[z] = (b.get(z,0)+1)%len(w)
        for i in range(max(int(r["stop"]) for r in contacts if int(r["m"])==m)):
            if path[i+q]!=(path[i][0]+u,path[i][1]+v) or a.get(path[i],0)!=b.get(path[i+q],0):
                raise ValueError("Not translating")
            active = [r for r in contacts if int(r["m"])==m and int(r["lo"])<=i<int(r["stop"])]
            if active:
                r, = active
                left,bottom,width,height = hull(path[i:i+q])
                right,top = left+width-1,bottom+height-1
                found = set()
                sites = set(a) | {(x-u,y-v) for x,y in b}
                for x,y in sites:
                    l,h = a.get((x,y),0), b.get((x+u,y+v),0)
                    if l==h:
                        continue
                    last = min((x-left)//u if u>0 else (right-x)//(-u),
                               (y-bottom)//v if v>0 else (top-y)//(-v))
                    for j in range(last+1):
                        if left<=x-j*u<=right and bottom<=y-j*v<=top:
                            found.add((j,x,y,l,h))
                corner = {"NE":(right,top),"SW":(left,bottom)}[r["tip"]]
                west,south,nx,ny = (int(r[k]) for k in ("west","south","width","height"))
                patch = {(0,x,y,start[x,y],0) for x in range(west,west+nx) for y in range(south,south+ny)}
                if found!=patch or corner!=(int(r["x"]),int(r["y"])) or (
                        0,*corner,int(r["phase"]),0) not in found:
                    raise ValueError((w,m,i,found,patch,corner))
                n += 1
                cells += len(found)
            for board,z in ((a,path[i]),(b,path[i+q])):
                board[z] = (board.get(z,0)+1)%len(w)
    print(w,n,"interrupted starts,",cells,"physical cell occurrences")
    return n,cells


def corner_probe():
    """Check all four corners, even when they lie in a later copy."""
    from generate_profiles import conflicts
    w,t = "LLRL",256241
    misses = 0
    for m,lo,stop in ((2,799,1161),(9,1183,1799)):
        q,d = 384*m,4*m
        path,start,_,_,_ = replay(w,t,q+stop)
        after = start.copy()
        for z in path[:q]:
            after[z] = (after.get(z,0)+1)%len(w)
        unequal = conflicts(start,after,d,d)
        sites = [r for r in rows("opposite-runs.csv") if r["rule"]==w and int(r["m"])==m]
        for i in range(lo,stop):
            x,y,width,height = hull(path[i:i+q])
            east,north = x+width-1,y+height-1
            found = set()
            for a,b in unequal:
                last = min((a-x)//d,(b-y)//d)
                for j in range(last+1):
                    if a<=east+j*d and b<=north+j*d:
                        found.add((a,b,j))
            records = {(int(r["x"]),int(r["y"]),0) for r in sites
                       if int(r["lo"])<=i-int(r["first"])<int(r["stop"])}
            hit = any(a-j*d in (x,east) and b-j*d in (y,north) for a,b,j in found)
            visible = 811<=i<1065 if m==2 else 1183<=i<1403 or 1415<=i<1449 or 1567<=i<1613
            if not found or found!=records or visible!=hit:
                raise ValueError(("Corner visibility",m,i,found))
            if i==799 and (found!={(-26,58,0),(-26,59,0)} or (east,y)!=(-26,57)):
                raise ValueError("Changed double-lag counterexample")
            misses += not hit
    if misses!=424:
        raise ValueError("Wrong number of failures missed by every corner")
    print("LLRL, 424 of 978 interrupted starts missed by all four corners of every copy")


def independent(checkout):
    schedules = {NORTH:expand("opposite-north.csv",200), SOUTH:expand("opposite-south.csv",200)}
    for w,t,p,dx,dy in CASES[:2]:
        previous(w,schedules[w])
        numerical((w,t,p,dx,dy,schedules[w]), set(schedules[w]))
    if generate()!=(HERE/"Opposite/SwitchData.lean").read_text():
        raise ValueError("Changed conditional entrance")
    if [patches(case) for case in CASES]!=[(48,48),(46,46),(406,1494)]:
        raise ValueError("Physical patch counts")
    corner_probe()
    sweep()
    if checkout:
        archived(schedules,checkout)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh",action="store_true")
    parser.add_argument("--numerical",action="store_true")
    parser.add_argument("--decider",type=Path)
    args = parser.parse_args()
    check(args.fresh)
    if args.numerical or args.decider:
        independent(args.decider)
