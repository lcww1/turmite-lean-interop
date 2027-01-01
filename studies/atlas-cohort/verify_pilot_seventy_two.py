"""Check every extension checkpoint, the frontier of each growing frame and the new proof."""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import re
import subprocess

import generate_pilot_seventy_two as gen
from verify_sparse import HERE, check_axioms, run

from verify_pilot_eight import BLOCK_TYPE, LITERALS, PANEL, decode, unpack

EXAMPLES = """
namespace AtlasFrontier.PilotSeventyTwo
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
attribute [local irreducible] walk
example : walk (ant band) blank 75497472 = checkpoint := reached
example (z : Cell) (hz : ¬grid3.Inside z) :
    ink (ant band) blank 75497472 z = 0 := outside z hz
example : Bridge172.Prior ↔ walk (ant band) checkpoint 24887296 =
    decode Bridge172.grid Bridge172.at100384768 := prior_iff
example (h : Remaining) : Classified band blank 100393112 172 1 true := conditional h
open PilotTwentyFour (Fits slots)
example : Fits rule grid0 ⟨0,1,0,1⟩ 75281045 :=
  (profile _ (by decide) _).mpr (by unfold PilotTwentyFour.Sub; decide)
example : ¬ Fits rule grid0 ⟨0,1,0,1⟩ 75281046 := fun h =>
  (by decide : ¬ (1:Nat) ≤ 0) ((profile _ (by decide) _).mp h).1
example : cost 16384 (fun n => slots grid0 (margins n)) = 637721 := totals.2.1
example : cost 16384 (fun t => PilotTwentyFour.area (choose 3 t)) = 639845 :=
  (bounded_attained (k := 3) (d := 16384) (by decide) (by unfold Offset; decide)).2.2.2
example (r : Nat → Replay.Frame) (ok : Valid 16384 r)
    (frames : List Replay.Frame) (limit : frames.length ≤ 3)
    (uses : ∀ t ∈ endpoints 16384, r t ∈ frames)
    (best : cost 16384 (fun t => PilotTwentyFour.area (r t)) = 639845) (z : Cell) :
    (r 72712192).Inside z ↔ grid2.Inside z :=
  unique_footprints (k := 3) (d := 16384) (by decide) (by unfold Offset; decide)
    r ok frames limit uses best 72712192 (by decide +kernel) z
example : minimumCost 4339 3 = minimumCost 4339 4 + 2124 := three_vs_four 4339
example : minimumCost 4340 3 = minimumCost 4340 4 + 2160 := three_vs_four 4340
example : minimumCost 13976 3 = minimumCost 13976 4 + 2160 := three_vs_four 13976
example : minimumCost 13977 3 = minimumCost 13977 4 + 2124 := three_vs_four 13977

-- Either a threshold of 1 or a threshold of 2 can save two slots.
open ThreeLevels (total Usable)
open TwoCapacities (assign saving)
example (p : Nat → Nat) (ok : Usable [1,2,3] id p) :
    7 ≤ total [1,2,3] p ∧
    (total [1,2,3] p = 7 ↔
      ∃ x ∈ [1,2,3], saving [1,2,3] id x 3 = 2 ∧
        ∀ t ∈ [1,2,3], p t = assign x 3 id t) := by
  have high (x : Nat) (hx : x ∈ [1,2,3]) : x ≤ 3 := by
    simp at hx
    omega
  have best (x : Nat) (hx : x ∈ [1,2,3]) :
      saving [1,2,3] id x 3 ≤ saving [1,2,3] id 1 3 := by
    simp at hx
    rcases hx with rfl | rfl | rfl <;> decide
  exact (TwoCapacities.optimal (ts := [1,2,3]) (d := id) high
    (fun _ ht => ht) ⟨3,by decide,rfl⟩ (a := 1) (by decide) best).2 p ok
end AtlasFrontier.PilotSeventyTwo
"""


def check_handoffs(expected,saved,values):
    """Check what each physical piece actually consumes, including the 67,108,864 checkpoint."""
    prior = (HERE/'PilotSixtyFour/SixtyFourData.lean').read_text()
    original = {name:unpack(h) for name,h in LITERALS.findall(prior)}
    (_,x,y,d,encoded), = [p for p in PANEL.findall(prior) if p[0]=='at67108864']
    original_end = int(x),int(y),d,encoded
    references = {key:key for key in values}
    joins,exits = [],[]
    ordinary = 0
    first = gen.START
    layer = 0
    cuts = sorted(set(range(first+16384,75497473,16384)) | set(gen.EXITS))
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
    if (ordinary!=504 or joins!=[1035,1045,1078,1083,1085,1087,1112,1115] or
            exits!=[1089,1112,1129]):
        raise ValueError('Unexpected block handoff or tile count')
    print(f'Checked {ordinary} direct snapshot references, {sum(joins):,} nonempty tiles '
          f'at eight joins and {sum(exits):,} rekeyed tiles at the three exits.',flush=True)


def check_sources():
    """Rerun the packed generator and compare all proposed modules byte for byte."""
    expected = {name:text for name,text in gen.sources()}
    extras = {'Plans','TwoCapacities','Offsets','Options','Penalty','Aligned','Footprints','Start','Joined'}
    if (len(expected)!=532 or {p.stem for p in gen.OUT.glob('*.lean')}!=set(expected)|extras or
            sum(n.startswith('Block') for n in expected)!=515 or
            sum(text.count('theorem part') for text in expected.values())!=8195):
        raise ValueError('Incorrect module, block or interval count')
    for name,text in expected.items():
        if (gen.OUT/(name+'.lean')).read_bytes()!=text.encode():
            raise ValueError(f'Incorrect generated text for {name}')
    print('Matched 532 generated files, 515 physical block pieces and 8,195 checked intervals.',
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
                n = (64+gen.NAMES.index(name[4:]))*gen.UNIT
                kind = 'from'
            elif name.startswith('after'):
                n,kind = int(name[5:]),'after'
            else:
                n,kind = int(name[2:]),'at'
            if kind in saved[n]:
                raise ValueError(f'Duplicate snapshot at {n}')
            saved[n][kind] = (int(x),int(y),d,data)
            uses += data.count('.node v')
    if set(saved)!=set(range(67108864,75497473,1024))|set(gen.EXITS):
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
    frames = [gen.box(i) for i in range(4)]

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
    for t in range(75497473):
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
            all_sides[(35+2*symmetric)**2]+=1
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
        if not (-288-16*symmetric<=point.real<272+16*symmetric and
                -288-16*symmetric<=point.imag<272+16*symmetric):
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
    if (crossings!=[(72700147,272-29j,1),(73676440,-88+272j,1j),(75281045,-289+80j,-1)] or
            (point,heading,field[address],len(field)-field.count(0))!=(-196-86j,1j,3,259134) or
            (lo,hi,low,high)!=(-290,274,-285,275)):
        raise ValueError('Wrong frame crossings or final board')
    if (counts!={1225:341,1260:59,1296:98,1332:14} or all_sides!={1225:341,1369:171} or
            [sum(k*v for k,v in c.items()) for c in [all_sides,counts]]!=[651824,637721]):
        raise ValueError('Wrong margin totals')
    check_offsets([t for t,_,_ in crossings], [w*h//256 for _,_,w,h in frames])
    if compared!=8206:
        raise ValueError(('Wrong coverage',compared))
    dense = b''.join(field[i*640+16:i*640+608] for i in range(32,608))
    if ((uses,len(values))!=(8909882,65053) or sha256(dense).hexdigest()!=
            '8ecd29a59fc016134aac163aa113e02783172b0afdd23f5faf58de23d51e2376'):
        raise ValueError('Unexpected final digest or reference count')
    print('Compared',compared,'tapes at',len(saved),'distinct clocks.')
    print('Nonempty tile references',uses,'from',len(values),'definitions.')
    print('Confirmed three crossings and four bounded menu optima.')
    print('592 by 576 frame SHA-256',sha256(dense).hexdigest(),flush=True)
    if forecast:
        future(field,point,heading,step)


def tradeoff(counts):
    """Independently compare subsets of the observed capacities."""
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
    cuts = (4339,12949,13976,16384)
    expected = [(342,59,98,13),(341,60,98,13),(341,60,97,14),(341,59,98,14)]
    optima = [(681984,645390,639738,637614),(681984,645497,639809,637649),
              (681984,645497,639845,637685),(681984,645497,639845,637721)]
    seen = {}
    penalties = Counter()
    for d in range(1,16385):
        times = range(gen.START+d,gen.STOP+1,16384)
        demands = [capacities[bisect_left(landings,t)] for t in times]
        row = bisect_left(cuts,d)
        a,b,c,e = expected[row]
        if demands!=[1225]*a+[1260]*b+[1296]*c+[1332]*e:
            raise ValueError(f'Wrong sample at offset {d}')
        histogram = Counter(demands)
        key = tuple(histogram.items())
        if key not in seen:
            seen[key] = tuple(tradeoff(histogram))
        costs = seen[key]
        if costs!=optima[row] or costs[2]-costs[3]!=36*b or costs[0]-costs[1]!=107*a:
            raise ValueError(f'Wrong capacity at offset {d}')
        penalties[costs[2]-costs[3]]+=1
    if len(seen)!=4 or penalties!={2124:6747,2160:9637}:
        raise ValueError('Wrong offset distribution')
    print('Checked 16,384 offsets. Exactly 6,747 incur the 2,124-slot penalty.')


def future(field,point,heading,step):
    """Continue numerically with independent margins, beyond the Lean proof."""
    west,east,south,north=-304,288,-288,288
    exits=[]
    counts=Counter()
    for t in range(75497472,83886080):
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
    if (exits!=[(78941650,139-289j,-1j),(82010472,-88+288j,1j)] or
            (point,heading,field[final],len(field)-field.count(0))!=(144-184j,-1j,7,275948) or
            counts!={1332:210,1369:187,1406:115} or
            sum(k*v for k,v in counts.items())!=697413 or
            tradeoff(counts)!=[719872,704332,697413]):
        raise ValueError('Unexpected projection')
    print('Numerical only. South and north at', [t for t,_,_ in exits],
          'with 697,413 tile slots. At 83,886,080 the ant is at (144, −184), south, '
          'phase 7, with 275,948 nonzero cells.')
    print('Numerical menu optima',tradeoff(counts))


def names():
    files = sorted(gen.OUT.glob('*.lean')) + [HERE/'PilotSeventyTwo.lean']
    result = []
    for path in files:
        text = path.read_text()
        namespace, = re.findall(r'^namespace (\S+)',text,re.M)
        result.extend(namespace+'.'+name for name in
                      re.findall(r'^theorem ([\w.]+)',text,re.M))
    if len(files)!=542 or len(result)!=8810 or len(result)!=len(set(result)):
        raise ValueError('Incorrect theorem inventory')
    return result


def kernel_replay(all_modules=False):
    """Recheck selected modules in the kernel, or every module added by the extension."""
    if all_modules:
        modules = ['PilotSeventyTwo']+['PilotSeventyTwo.'+p.stem for p in gen.OUT.glob('*.lean')]
        targets = ['PilotSeventyTwo']
    else:
        # Both pieces of each block that contains a change of frame.
        pieces = [f'Block{n}' for t in gen.EXITS for n in (t,(t//16384+1)*16384)]
        joins = ('Frames','Plans','TwoCapacities','Offsets','Options','Penalty','Aligned','Footprints','Start','Joined')
        modules = ['PilotSeventyTwo.'+n for n in (*joins,*gen.NAMES,*pieces)]
        targets = modules
    output = run(HERE,'lake','env','leanchecker','--verbose',*targets,
                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout
    print(output,end='')
    if sorted(re.findall(r'^replaying (\S+)',output,re.M))!=sorted(modules):
        raise ValueError('Wrong kernel replay coverage')
    if not all_modules:
        # leanchecker matches prefixes. Ask it directly to replay just the root file.
        run(HERE,'lake','env','lean','--stdin',
            input='import LeanChecker\n#eval replayFromImports `PilotSeventyTwo\n')
        print('replaying PilotSeventyTwo')


def audit(all_modules=False):
    run(HERE,'lake','build','PilotSeventyTwo')
    targets = names()
    check_axioms(HERE,['PilotSeventyTwo'],targets,EXAMPLES)
    csv = run(HERE,'lake','env','lean','--run','PilotSeventyTwoExport.lean',
              stdout=subprocess.PIPE).stdout
    if csv!='rule,clock,steps\nLLRRRLLLLLLRRLRL,100393112,75497472\n':
        raise ValueError('Wrong prefix export')
    print(len(targets),'axiom reports. Pilot export matches.',flush=True)
    kernel_replay(all_modules)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--forecast',action='store_true',help='also explore through 83,886,080')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--replay-only',action='store_true',help='source and Python checks only, skip Lean')
    mode.add_argument('--all-modules',action='store_true',
                      help='also replay every proof module instead of the selected 25')
    options=parser.parse_args()
    replay(check_sources(), options.forecast)
    if options.replay_only:
        print('Python checks only. No proof build or kernel verification requested.')
    else:
        audit(options.all_modules)
