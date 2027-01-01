"""Check every extension checkpoint, the frontier of each growing frame and the new proof."""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import re
import subprocess

import generate_pilot_fifty_six as gen
from verify_sparse import HERE, check_axioms, run

from verify_pilot_eight import BLOCK_TYPE, LITERALS, PANEL, decode, unpack

EXAMPLES = """
namespace AtlasFrontier.PilotFiftySix
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
attribute [local irreducible] walk
example : walk (ant band) blank 58720256 = checkpoint := reached
example (z : Cell) (hz : ¬grid2.Inside z) :
    ink (ant band) blank 58720256 z = 0 := outside z hz
example : Bridge172.Prior ↔ walk (ant band) checkpoint 41664512 =
    decode Bridge172.grid Bridge172.at100384768 := prior_iff
example (h : Remaining) : Classified band blank 100393112 172 1 true := conditional h
open PilotTwentyFour (Fits slots)
example : Fits rule grid0 ⟨0,0,0,1⟩ 56975451 :=
  (profile _ (by decide) _).mpr (by unfold PilotTwentyFour.Sub; decide)
example : ¬ Fits rule grid0 ⟨0,0,0,1⟩ 56975452 := fun h =>
  (by decide : ¬ (1:Nat) ≤ 0) ((profile _ (by decide) _).mp h).2.1
example : cost 16384 (fun n => slots grid0 (margins n)) = 559251 := totals.2.1
example : cost 16384 (fun t => PilotTwentyFour.area (choose 2 t)) = 561099 :=
  (bounded_attained (k := 2) (d := 16384) (by decide) (by unfold Offset; decide)).2.2.2
example (r : Nat → Replay.Frame) (ok : Valid 16384 r)
    (frames : List Replay.Frame) (limit : frames.length ≤ 2)
    (uses : ∀ t ∈ endpoints 16384, r t ∈ frames)
    (best : cost 16384 (fun t => PilotTwentyFour.area (r t)) = 561099) (z : Cell) :
    (r 51249152).Inside z ↔ grid1.Inside z :=
  unique_footprints (k := 2) (d := 16384) (by decide) (by unfold Offset; decide)
    r ok frames limit uses best 51249152 (by decide +kernel) z
example : minimumCost 4388 2 = minimumCost 4388 3 + 1881 := two_vs_three 4388
example : minimumCost 4389 2 = minimumCost 4389 3 + 1848 := two_vs_three 4389
example : minimumCost 8283 2 = 561066 ∧ minimumCost 8284 2 = 561099 := by decide +kernel

-- Equal fees need not force a unique sequence of capacities.
open ThreeLevels (Usable total)
example (p : Nat → Nat) (ok : Usable [1,2,3] id p) :
    7 ≤ total [1,2,3] p ∧
    (total [1,2,3] p = 7 ↔
      (∀ t ∈ [1,2,3], p t = ThreeLevels.raiseTo 1 2 id t) ∨
      (∀ t ∈ [1,2,3], p t = ThreeLevels.raiseTo 2 3 id t)) := by
  have h := (ThreeLevels.optimal (ts := [1,2,3]) (d := id)
    (show 1 < 2 by decide) (show 2 < 3 by decide)
    (fun _ ht => ht) ⟨3,by decide,rfl⟩).2 p ok
  have l : ThreeLevels.fee [1,2,3] id 1 2 = 1 := by decide
  have r : ThreeLevels.fee [1,2,3] id 2 3 = 1 := by decide
  simp only [l,r,Nat.le_refl,true_and] at h
  exact h
end AtlasFrontier.PilotFiftySix
"""


def check_handoffs(expected,saved,values):
    """Check what each physical piece actually consumes, including the 50,331,648 checkpoint."""
    prior = (HERE/'PilotFortyEight/FortyEightData.lean').read_text()
    original = {name:unpack(h) for name,h in LITERALS.findall(prior)}
    (_,x,y,d,encoded), = [p for p in PANEL.findall(prior) if p[0]=='at50331648']
    original_end = int(x),int(y),d,encoded
    references = {key:key for key in values}
    joins,exits = [],[]
    ordinary = 0
    first = gen.START
    layer = 0
    cuts = sorted(set(range(first+16384,58720257,16384)) | set(gen.EXITS))
    for end in cuts:
        (decl,grid,source,target,length), = BLOCK_TYPE.findall(expected[f'Block{end}'])
        before = original_end if first==gen.START else saved[first]['at']
        if first%1048576==0:
            want = 'from'+gen.NAMES[len(joins)]
            after = saved[first]['from']
            left = decode(before[3],original if first==gen.START else values)
            if before[:3]!=after[:3] or left!=decode(after[3],values):
                raise ValueError(f'Changed complete state at stage join {first}')
            joins.append(len(left))
        elif first in gen.EXITS:
            want = f'after{first}'
            after = saved[first]['after']
            width = gen.box(layer)[2]//16
            new_width = gen.box(layer+1)[2]//16
            dx,_,dy,_ = gen.PADDING[layer]
            left = decode(before[3],references)
            shifted = {(k//width+dy)*new_width+k%width+dx:v for k,v in left.items()}
            if before[:3]!=after[:3] or shifted!=decode(after[3],references):
                raise ValueError(f'Changed tile reference or pose at padding {first}')
            exits.append(len(shifted))
            layer += 1
        else:
            want = f'at{first}'
            ordinary += 1
        if (decl,grid,source,target,length)!=(str(end),str(layer),want,str(end),str(end-first)):
            raise ValueError(f'Incorrect block handoff at {first}')
        first = end
    if (ordinary!=504 or joins!=[895,914,926,933,936,937,952,973] or
            exits!=[907,955]):
        raise ValueError('Unexpected block handoff or tile count')
    print(f'Checked {ordinary} direct snapshot references, {sum(joins):,} nonempty tiles '
          f'at eight joins and {sum(exits):,} rekeyed tiles at the two exits.',flush=True)


def check_sources():
    """Rerun the packed generator and compare all proposed modules byte for byte."""
    expected = {name:text for name,text in gen.sources()}
    extras = {'Plans','ThreeLevels','Offsets','Options','Penalty','Aligned','Footprints','North','Joined'}
    if (len(expected)!=531 or {p.stem for p in gen.OUT.glob('*.lean')}!=set(expected)|extras or
            sum(n.startswith('Block') for n in expected)!=514 or
            sum(text.count('theorem part') for text in expected.values())!=8210):
        raise ValueError('Incorrect module, block or interval count')
    for name,text in expected.items():
        if (gen.OUT/(name+'.lean')).read_bytes()!=text.encode():
            raise ValueError(f'Incorrect generated text for {name}')
    print('Matched 531 generated files, 514 physical block pieces and 8,210 checked intervals.',
          flush=True)
    return expected


def replay(expected,forecast=False):
    """Follow the ant from blank on a flat array. Compare complete checkpoint boards.

    The simulation reads a phase from one cell, independent of the packed
    board. The parallel tile copies are used only for comparisons.
    """
    saved = defaultdict(dict)
    values = {}
    uses = 0
    for text in expected.values():
        for name,literal in LITERALS.findall(text):
            if name in values:
                raise ValueError('Repeated tile definition')
            values[name] = unpack(literal)
        for name,x,y,d,data in PANEL.findall(text):
            if name.startswith('from'):
                n = (48+gen.NAMES.index(name[4:]))*gen.UNIT
                kind = 'from'
            elif name.startswith('after'):
                n,kind = int(name[5:]),'after'
            else:
                n,kind = int(name[2:]),'at'
            if kind in saved[n]:
                raise ValueError(f'Duplicate snapshot at {n}')
            saved[n][kind] = (int(x),int(y),d,data)
            uses += data.count('.node v')
    if set(saved)!=set(range(50331648,58720257,1024))|set(gen.EXITS)|set(range(54411776,54427648,1024)):
        raise ValueError('Unexpected checkpoint times')
    for n,batch in saved.items():
        kinds = set()
        if n>gen.START:
            kinds.add('at')
        if n in gen.EXITS:
            kinds.add('after')
        if n%1048576==0 and n<gen.STOP:
            kinds.add('from')
        if set(batch)!=kinds:
            raise ValueError('Faulty reuse at '+str(n))

    check_handoffs(expected,saved,values)
    word = 'LLRRRLLLLLLRRLRL'
    faces = {1j:'north',1:'east',-1j:'south',-1:'west'}
    step = [1j if c=='L' else -1j for c in word]
    # A spare margin on every side accommodates the optional forecast.
    field = bytearray(640*640)
    tiles = {}
    point,heading = 0j,1j
    layers,compared = 0,0
    crossings = []
    counts = Counter()
    all_sides = Counter()
    frames = [gen.box(i) for i in range(3)]

    def compare(t,kind,k):
        nonlocal compared
        a,b,face,encoded = saved[t][kind]
        if point!=complex(a,b) or faces[heading]!=face:
            raise ValueError(f'Pose mismatch for {kind} snapshot at {t}')
        packed = decode(encoded,values)
        left,bottom,w,h = frames[k]
        width = w//16
        if len(packed)!=len(tiles):
            raise ValueError(f'Wrong tile count for {kind} snapshot at {t}')
        for (i,j),tile in tiles.items():
            col,row = i-20-left//16,j-20-bottom//16
            if not (0<=col<width and 0<=row<h//16 and packed.get(col+row*width)==tile):
                raise ValueError(f'Tape mismatch for {kind} snapshot at {t}')
        compared += 1

    lo=hi=low=high=0
    symmetric=0
    left,bottom,w,h=frames[0]
    for t in range(58720257):
        x,y = int(point.real)+320,int(point.imag)+320
        if not (0<=x<640 and 0<=y<640):
            raise ValueError('Departure outside the independent tape')
        address = y*640+x
        if t in saved:
            for kind in saved[t]:
                if kind!='after':
                    compare(t,kind,layers)
        if t>gen.START and t%16384==0:
            counts[w*h//256]+=1
            all_sides[(33+2*symmetric)*(32+2*symmetric)]+=1
            if ((int(lo)//16,int(hi)//16,int(low)//16,int(high)//16)!=
                    (left//16,(left+w)//16-1,bottom//16,(bottom+h)//16-1)):
                raise ValueError(f'Frame not minimal at {t}')
        if t==gen.STOP:
            break
        if not (left<=point.real<left+w and bottom<=point.imag<bottom+h):
            crossings.append((t,point,heading))
            layers+=1
            compare(t,'after',layers)
            left,bottom,w,h=frames[layers]
        if not (-272-16*symmetric<=point.real<256+16*symmetric and
                -272-16*symmetric<=point.imag<240+16*symmetric):
            symmetric+=1
        lo,hi=min(lo,point.real),max(hi,point.real)
        low,high=min(low,point.imag),max(high,point.imag)
        c = field[address]
        field[address] = (c+1)%16
        corner = x//16,y//16
        if corner not in tiles:
            tiles[corner] = bytearray(256)
        tile = tiles[corner]
        tile[16*(y%16)+x%16] = field[address]
        if not field[address] and not any(tile):
            del tiles[corner]
        heading *= step[c]
        point += heading
    if (crossings!=[(51253540,72+240j,1j),(56975451,256-45j,1)] or
            (point,heading,field[address],len(field)-field.count(0))!=(38+148j,1j,7,218936) or
            (lo,hi,low,high)!=(-266,257,-272,246)):
        raise ValueError('Wrong frame crossings or final board')
    if (counts!={1056:56,1089:349,1122:107} or all_sides!={1056:56,1190:456} or
            [sum(k*v for k,v in c.items()) for c in [all_sides,counts]]!=[601776,559251]):
        raise ValueError('Wrong margin totals')
    check_offsets([t for t,_,_ in crossings], [w*h//256 for _,_,w,h in frames])
    if compared!=8220:
        raise ValueError(('Wrong coverage',compared))
    dense = b''.join(field[i*640+48:i*640+592] for i in range(48,576))
    if ((uses,len(values))!=(7702216,64104) or sha256(dense).hexdigest()!=
            '81bcd10875559bc534e4d5a355d317715ed049fb0712864db7ef08646832c676'):
        raise ValueError('Unexpected final digest or reference count')
    print('Compared',compared,'tapes at',len(saved),'distinct clocks.')
    print('Nonempty tile references',uses,'from',len(values),'definitions.')
    print('Confirmed both crossings and three bounded menu optima.')
    print('544 by 528 frame SHA-256',sha256(dense).hexdigest(),flush=True)
    if forecast:
        future(field,point,heading,step)


def tradeoff(counts):
    """Search the finite set of capacity menus justified by PilotFiftySix.Options."""
    levels = sorted(counts)
    costs = []
    for k in range(1,len(levels)+1):
        ranked = sorted((sum(n*min(s for s in offer if s>=x) for x,n in counts.items()),offer)
                        for limit in range(1,k+1) for offer in combinations(levels,limit)
                        if levels[-1] in offer)
        if len(ranked)>1 and ranked[0][0]==ranked[1][0]:
            raise ValueError('Optimal menu is not unique')
        costs.append(ranked[0][0])
    return costs


def check_offsets(landings, capacities):
    """Enumerate the samples directly and optimize once for each distinct histogram."""
    cuts = (4388,8283,16384)
    optima = [(574464,561066,559185),(574464,561066,559218),(574464,561099,559251)]
    seen = {}
    penalties = Counter()
    for d in range(1,16385):
        times = range(gen.START+d,gen.STOP+1,16384)
        demands = [capacities[bisect_left(landings,t)] for t in times]
        low = 57 if d<=4388 else 56
        middle = 350 if 4388<d<=8283 else 349
        if demands!=[1056]*low+[1089]*middle+[1122]*(512-low-middle):
            raise ValueError(f'Wrong sample at offset {d}')
        histogram = Counter(demands)
        key = tuple(histogram.items())
        if key not in seen:
            seen[key] = tuple(tradeoff(histogram))
        costs = seen[key]
        if costs!=optima[bisect_left(cuts,d)] or costs[1]-costs[2]!=33*low:
            raise ValueError(f'Wrong capacity at offset {d}')
        penalties[costs[1]-costs[2]]+=1
    if len(seen)!=3 or penalties!={1848:11996,1881:4388}:
        raise ValueError('Wrong offset distribution')
    print('Checked 16,384 offsets. Exactly 11,996 incur the 1,848-slot penalty.')


def future(field,point,heading,step):
    """Continue numerically with independent margins, beyond the Lean proof."""
    west,east,south,north=-272,272,-272,256
    exits=[]
    counts=Counter()
    for t in range(58720256,67108864):
        x,y=int(point.real)+320,int(point.imag)+320
        if not (0<=x<640 and 0<=y<640):
            raise ValueError('Forecast left the larger grid')
        if not (west<=point.real<east and south<=point.imag<north):
            exits.append((t,point,heading))
            west-=16*(point.real<west)
            east+=16*(point.real>=east)
            south-=16*(point.imag<south)
            north+=16*(point.imag>=north)
        if (t+1)%16384==0:
            counts[(east-west)*(north-south)//256]+=1
        address=y*640+x
        c=field[address]
        field[address]=(c+1)%16
        heading*=step[c]
        point+=heading
    final=(int(point.imag)+320)*640+int(point.real)+320
    if (exits!=[(59485794,71-273j,-1j),(62894485,-273+60j,-1),(63229020,-114+256j,1j)] or
            (point,heading,field[final],len(field)-field.count(0))!=(152-96j,1j,10,234634) or
            counts!={1122:46,1156:208,1190:21,1225:237} or
            sum(k*v for k,v in counts.items())!=607375 or
            tradeoff(counts)!=[627200,609674,608110,607375]):
        raise ValueError('Unexpected projection')
    print('Numerical only. South, west, north at', [t for t,_,_ in exits],
          'with 607,375 tile slots. At 67,108,864 the ant is at (152, −96), north, '
          'phase 10, with 234,634 nonzero cells.')
    print('Numerical menu optima',tradeoff(counts))


def names():
    files = sorted(gen.OUT.glob('*.lean')) + [HERE/'PilotFiftySix.lean']
    result = []
    for path in files:
        text = path.read_text()
        namespace, = re.findall(r'^namespace (\S+)',text,re.M)
        result.extend(namespace+'.'+name for name in
                      re.findall(r'^theorem ([\w.]+)',text,re.M))
    if len(files)!=541 or len(result)!=8807 or len(result)!=len(set(result)):
        raise ValueError('Incorrect theorem inventory')
    return result


def kernel_replay(all_modules=False):
    """Recheck selected modules in the kernel, or every module added by the extension."""
    if all_modules:
        modules = ['PilotFiftySix']+['PilotFiftySix.'+p.stem for p in gen.OUT.glob('*.lean')]
        targets = ['PilotFiftySix']
    else:
        # Both pieces at each change of frame, plus the one block with shorter intervals.
        pieces = [f'Block{n}' for t in gen.EXITS for n in (t,(t//16384+1)*16384)]
        joins = ('Block54427648','Frames','Plans','ThreeLevels','Offsets','Options','Penalty','Aligned','Footprints','North','Joined')
        modules = ['PilotFiftySix.'+n for n in (*joins,*gen.NAMES,*pieces)]
        targets = modules
    output = run(HERE,'lake','env','leanchecker','--verbose',*targets,
                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout
    print(output,end='')
    if sorted(re.findall(r'^replaying (\S+)',output,re.M))!=sorted(modules):
        raise ValueError('Wrong kernel replay coverage')
    if not all_modules:
        # leanchecker matches prefixes. Ask it directly to replay just the root file.
        run(HERE,'lake','env','lean','--stdin',
            input='import LeanChecker\n#eval replayFromImports `PilotFiftySix\n')
        print('replaying PilotFiftySix')


def audit(all_modules=False):
    run(HERE,'lake','build','PilotFiftySix')
    targets = names()
    check_axioms(HERE,['PilotFiftySix'],targets,EXAMPLES)
    csv = run(HERE,'lake','env','lean','--run','PilotFiftySixExport.lean',
              stdout=subprocess.PIPE).stdout
    if csv!='rule,clock,steps\nLLRRRLLLLLLRRLRL,100393112,58720256\n':
        raise ValueError('Wrong prefix export')
    print(len(targets),'axiom reports. Pilot export matches.',flush=True)
    kernel_replay(all_modules)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--forecast',action='store_true',help='also explore through 67,108,864')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--replay-only',action='store_true',help='source and Python checks only, skip Lean')
    mode.add_argument('--all-modules',action='store_true',
                      help='also replay every proof module instead of the selected 24')
    options=parser.parse_args()
    replay(check_sources(), options.forecast)
    if options.replay_only:
        print('Python checks only. No proof build or kernel verification requested.')
    else:
        audit(options.all_modules)
