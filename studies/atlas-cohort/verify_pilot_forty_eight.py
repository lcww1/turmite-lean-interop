"""Check every extension checkpoint, the frontier of each growing frame and the new proof."""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import re
import subprocess

import generate_pilot_forty_eight as gen
from verify_sparse import HERE, check_axioms, run

from verify_pilot_eight import BLOCK_TYPE, LITERALS, PANEL, decode, unpack

EXAMPLES = """
namespace AtlasFrontier.PilotFortyEight
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
attribute [local irreducible] walk
example : walk (ant band) blank 50331648 = checkpoint := reached
example (z : Cell) (hz : ¬grid5.Inside z) :
    ink (ant band) blank 50331648 z = 0 := outside z hz
example : Bridge172.Prior ↔ walk (ant band) checkpoint 50053120 =
    decode Bridge172.grid Bridge172.at100384768 := prior_iff
example (h : Remaining) : Classified band blank 100393112 172 1 true := conditional h
open PilotTwentyFour (Fits slots)
example : Fits rule grid0 ⟨0,0,0,1⟩ 42700994 :=
  (profile _ (by decide) _).mpr (by unfold PilotTwentyFour.Sub; decide)
example : ¬ Fits rule grid0 ⟨0,0,0,1⟩ 42700995 := fun h =>
  (by decide : ¬ (1:Nat) ≤ 0) ((profile _ (by decide) _).mp h).2.2.1
example : cost 16384 (fun n => slots grid0 (margins n)) = 507936 := totals.2.1
example : cost 16384 (fun t => PilotTwentyFour.area (choose 5 t)) = 507967 :=
  (bounded_attained (k := 5) (d := 16384) (by decide) (by unfold Offset; decide)).2.2.2
example (r : Nat → Replay.Frame) (ok : Valid 16384 r)
    (frames : List Replay.Frame) (limit : frames.length ≤ 5)
    (uses : ∀ t ∈ endpoints 16384, r t ∈ frames)
    (best : cost 16384 (fun t => PilotTwentyFour.area (r t)) = 507967) (z : Cell) :
    (r 42696704).Inside z ↔ grid2.Inside z :=
  unique_footprints (k := 5) (d := 16384) (by decide) (by unfold Offset; decide)
    r ok frames limit uses best 42696704 (by decide +kernel) z
example : minimumCost 4290 5 = minimumCost 4290 6 + 31 := five_vs_six 4290
example : minimumCost 4291 5 = minimumCost 4291 6 := five_vs_six 4291
example : minimumCost 13504 5 = minimumCost 13504 6 := five_vs_six 13504
example : minimumCost 13505 5 = minimumCost 13505 6 + 31 := five_vs_six 13505
end AtlasFrontier.PilotFortyEight
"""


def check_handoffs(expected,saved,values):
    """Check what each physical piece actually consumes, including the 41,943,040 checkpoint."""
    prior = (HERE/'PilotForty/FortyData.lean').read_text()
    original = {name:unpack(h) for name,h in LITERALS.findall(prior)}
    (_,x,y,d,encoded), = [p for p in PANEL.findall(prior) if p[0]=='at41943040']
    original_end = int(x),int(y),d,encoded
    references = {key:key for key in values}
    joins,exits = [],[]
    ordinary = 0
    first = gen.START
    layer = 0
    cuts = sorted(set(range(first+16384,50331649,16384)) | set(gen.EXITS))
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
    if (ordinary!=504 or joins!=[777,787,787,820,848,862,872,881] or
            exits!=[780,784,831,848,887]):
        raise ValueError('Unexpected block handoff or tile count')
    print(f'Checked {ordinary} direct snapshot references, {sum(joins):,} nonempty tiles '
          f'at eight joins and {sum(exits):,} rekeyed tiles at the five exits.',flush=True)


def check_sources():
    """Rerun the packed generator and compare all proposed modules byte for byte."""
    expected = {name:text for name,text in gen.sources()}
    extras = {'Plans','Offsets','Options','Penalty','Aligned','Footprints','North','Joined'}
    if (len(expected)!=534 or {p.stem for p in gen.OUT.glob('*.lean')}!=set(expected)|extras or
            sum(n.startswith('Block') for n in expected)!=517 or
            sum(text.count('theorem part') for text in expected.values())!=8197):
        raise ValueError('Incorrect module, block or interval count')
    for name,text in expected.items():
        if (gen.OUT/(name+'.lean')).read_bytes()!=text.encode():
            raise ValueError(f'Incorrect generated text for {name}')
    print('Matched 534 generated files, 517 physical block pieces and 8,197 checked intervals.',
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
                n = (40+gen.NAMES.index(name[4:]))*gen.UNIT
                kind = 'from'
            elif name.startswith('after'):
                n,kind = int(name[5:]),'after'
            else:
                n,kind = int(name[2:]),'at'
            if kind in saved[n]:
                raise ValueError(f'Duplicate snapshot at {n}')
            saved[n][kind] = (int(x),int(y),d,data)
            uses += data.count('.node v')
    if set(saved)!=set(range(41943040,50331649,1024))|set(gen.EXITS):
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
    frames = [gen.box(i) for i in range(6)]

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
    for t in range(50331649):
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
            all_sides[(31+2*symmetric)*(29+2*symmetric)]+=1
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
        if not (-256-16*symmetric<=point.real<240+16*symmetric and
                -240-16*symmetric<=point.imag<224+16*symmetric):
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
    if (crossings!=[(42693824,56+224j,1j),(42700994,49-241j,-1j),(45173967,240-97j,1),
                    (46178434,55-257j,-1j),(49911361,-257+34j,-1)] or
            (point,heading,field[address],len(field)-field.count(0))!=(-52-2j,1j,4,201858) or
            (lo,hi,low,high)!=(-259,247,-268,237)):
        raise ValueError('Wrong frame crossings or final board')
    if (counts!={899:45,930:1,961:151,992:61,1024:228,1056:26} or
            all_sides!={899:45,1023:213,1155:254} or
            [sum(k*v for k,v in c.items()) for c in [all_sides,counts]]!=[551724,507936]):
        raise ValueError('Wrong margin totals')
    check_offsets([t for t,_,_ in crossings], [w*h//256 for _,_,w,h in frames])
    if compared!=8210:
        raise ValueError(('Wrong coverage',compared))
    dense = b''.join(field[i*640+48:i*640+576] for i in range(48,560))
    if ((uses,len(values))!=(6867752,63298) or sha256(dense).hexdigest()!=
            '4e27dee425bc712f5dd5c5d0cece7208a188574a20b5f88f7214f3223b283059'):
        raise ValueError('Unexpected final digest or reference count')
    print('Compared',compared,'tapes at',len(saved),'distinct clocks.')
    print('Nonempty tile references',uses,'from',len(values),'definitions.')
    print('Confirmed all five crossings and six bounded menu optima.')
    print('528 by 512 frame SHA-256',sha256(dense).hexdigest(),flush=True)
    if forecast:
        future(field,point,heading,step)


def tradeoff(counts):
    """Search the finite set of capacity menus justified by PilotFortyEight.Options."""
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
    cuts = (3279,4290,5697,8322,13504,16384)
    optima = [(540672,521862,512614,509762,507810,507779),
              (540672,521957,512677,509825,507841,507810),
              (540672,521957,512677,509825,507841,507841),
              (540672,521957,512709,509857,507873,507873),
              (540672,521957,512709,509857,507905,507905),
              (540672,521957,512709,509919,507967,507936)]
    seen = {}
    penalties = Counter()
    for d in range(1,16385):
        times = range(gen.START+d,gen.STOP+1,16384)
        demands = [capacities[bisect_left(landings,t)] for t in times]
        short = [i for i,v in enumerate(demands) if v==930]
        expected = [46] if d<=4290 else [45] if d>13504 else []
        if len(demands)!=512 or short!=expected:
            raise ValueError(f'Wrong sample at offset {d}')
        histogram = Counter(demands)
        key = tuple(histogram.items())
        if key not in seen:
            costs = tradeoff(histogram)
            seen[key] = tuple(costs+[costs[-1]]*(6-len(costs)))
        costs = seen[key]
        if costs!=optima[bisect_left(cuts,d)] or costs[4]-costs[5]!=31*len(short):
            raise ValueError(f'Wrong capacity at offset {d}')
        penalties[costs[4]-costs[5]]+=1
    if len(seen)!=6 or penalties!={0:9214,31:7170}:
        raise ValueError('Wrong offset totals')
    print('Checked 16,384 offsets. Exactly 7,170 incur the 31-slot penalty.')


def future(field,point,heading,step):
    """Continue numerically with independent margins, beyond the Lean proof."""
    west,east,south,north=-272,256,-272,240
    exits=[]
    counts=Counter()
    for t in range(50331648,58720256):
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
    if (exits!=[(51253540,72+240j,1j),(56975451,256-45j,1)] or
            (point,heading,field[final],len(field)-field.count(0))!=(38+148j,1j,7,218936) or
            counts!={1056:56,1089:349,1122:107} or
            sum(k*v for k,v in counts.items())!=559251 or
            tradeoff(counts)!=[574464,561099,559251]):
        raise ValueError('Unexpected projection')
    print('Numerical only. North, east at', [t for t,_,_ in exits],
          'with 559,251 tile slots. At 58,720,256 the ant is at (38, 148), north, '
          'phase 7, with 218,936 nonzero cells.')
    print('Numerical menu optima',tradeoff(counts))


def names():
    files = sorted(gen.OUT.glob('*.lean')) + [HERE/'PilotFortyEight.lean']
    result = []
    for path in files:
        text = path.read_text()
        namespace, = re.findall(r'^namespace (\S+)',text,re.M)
        result.extend(namespace+'.'+name for name in
                      re.findall(r'^theorem ([\w.]+)',text,re.M))
    if len(files)!=543 or len(result)!=8808 or len(result)!=len(set(result)):
        raise ValueError('Incorrect theorem inventory')
    return result


def kernel_replay(all_modules=False):
    """Recheck selected modules in the kernel, or every module added by the extension."""
    if all_modules:
        modules = ['PilotFortyEight']+['PilotFortyEight.'+p.stem for p in gen.OUT.glob('*.lean')]
        targets = ['PilotFortyEight']
    else:
        # Both pieces of each block that contains a change of frame.
        pieces = [f'Block{n}' for t in gen.EXITS for n in (t,(t//16384+1)*16384)]
        joins = ('Frames','Plans','Offsets','Options','Penalty','Aligned','Footprints','North','Joined')
        modules = ['PilotFortyEight.'+n for n in (*joins,*gen.NAMES,*pieces)]
        targets = modules
    output = run(HERE,'lake','env','leanchecker','--verbose',*targets,
                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout
    print(output,end='')
    if sorted(re.findall(r'^replaying (\S+)',output,re.M))!=sorted(modules):
        raise ValueError('Wrong kernel replay coverage')
    if not all_modules:
        # leanchecker matches prefixes. Ask it directly to replay just the root file.
        run(HERE,'lake','env','lean','--stdin',
            input='import LeanChecker\n#eval replayFromImports `PilotFortyEight\n')
        print('replaying PilotFortyEight')


def audit(all_modules=False):
    run(HERE,'lake','build','PilotFortyEight')
    targets = names()
    check_axioms(HERE,['PilotFortyEight'],targets,EXAMPLES)
    csv = run(HERE,'lake','env','lean','--run','PilotFortyEightExport.lean',
              stdout=subprocess.PIPE).stdout
    if csv!='rule,clock,steps\nLLRRRLLLLLLRRLRL,100393112,50331648\n':
        raise ValueError('Wrong prefix export')
    print(len(targets),'axiom reports. Pilot export matches.',flush=True)
    kernel_replay(all_modules)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--forecast',action='store_true',help='also explore through 58,720,256')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--replay-only',action='store_true',help='source and Python checks only, skip Lean')
    mode.add_argument('--all-modules',action='store_true',
                      help='also replay every proof module instead of the selected 28')
    options=parser.parse_args()
    replay(check_sources(), options.forecast)
    if options.replay_only:
        print('Python checks only. No proof build or kernel verification requested.')
    else:
        audit(options.all_modules)
