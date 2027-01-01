"""Check every extension checkpoint, the frontier of each growing frame and the new proof."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import re
import subprocess

import generate_pilot_thirty_two as gen
from verify_sparse import HERE, check_axioms, run

from verify_pilot_eight import BLOCK_TYPE, LITERALS, PANEL, decode, unpack

EXAMPLES = """
namespace AtlasFrontier.PilotThirtyTwo
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
attribute [local irreducible] walk
example : walk (ant band) blank 33554432 = checkpoint := reached
example (z : Cell) (hz : ¬grid5.Inside z) :
    ink (ant band) blank 33554432 z = 0 := outside z hz
example : Bridge172.Prior ↔ walk (ant band) checkpoint 66830336 =
    decode Bridge172.grid Bridge172.at100384768 := prior_iff
example (h : Remaining) : Classified band blank 100393112 172 1 true := conditional h
open PilotTwentyFour (Fits slots)
example : Fits rule grid0 ⟨1,1,1,1⟩ 32973459 :=
  (profile _ (by decide) _).mpr (by unfold PilotTwentyFour.Sub; decide)
example : ¬ Fits rule grid0 ⟨1,1,1,1⟩ 32973460 := fun h =>
  (by decide : ¬ (2:Nat) ≤ 1) ((profile _ (by decide) _).mp h).2.1
example : cost (fun n => slots grid0 (margins n)) = 352496 := totals.2.1
example : cost (fun t => PilotTwentyFour.area (choose 5 t)) = 352704 :=
  (bounded_attained (k := 5) (by decide)).2.2.2
end AtlasFrontier.PilotThirtyTwo
"""


def check_handoffs(expected,saved,values):
    """Check what each physical piece actually consumes, including the 25,165,824 checkpoint."""
    prior = (HERE/'PilotTwentyFour/TwentyFourData.lean').read_text()
    original = {name:unpack(h) for name,h in LITERALS.findall(prior)}
    (_,x,y,d,encoded), = [p for p in PANEL.findall(prior) if p[0]=='at25165824']
    original_end = int(x),int(y),d,encoded
    references = {key:key for key in values}
    joins,exits = [],[]
    ordinary = 0
    first = gen.START
    layer = 0
    cuts = sorted(set(range(first+16384,33554433,16384)) | set(gen.EXITS))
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
    if (ordinary!=504 or joins!=[537,545,555,562,574,589,611,631] or
            exits!=[549,557,564,608,634]):
        raise ValueError('Unexpected block handoff or tile count')
    print(f'Checked {ordinary} direct snapshot references, {sum(joins):,} nonempty tiles '
          f'at eight joins and {sum(exits):,} rekeyed tiles at the five exits.',flush=True)


def check_sources():
    """Rerun the packed generator and compare all proposed modules byte for byte."""
    expected = {name:text for name,text in gen.sources()}
    extras = {'Plans','Options','Aligned','East','Joined'}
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
                n = (24+gen.NAMES.index(name[4:]))*gen.UNIT
                kind = 'from'
            elif name.startswith('after'):
                n,kind = int(name[5:]),'after'
            else:
                n,kind = int(name[2:]),'at'
            if kind in saved[n]:
                raise ValueError(f'Duplicate snapshot at {n}')
            saved[n][kind] = (int(x),int(y),d,data)
            uses += data.count('.node v')
    if set(saved)!=set(range(25165824,33554433,1024))|set(gen.EXITS):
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
    field = bytearray(512*512)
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
            col,row = i-16-left//16,j-16-bottom//16
            if not (0<=col<width and 0<=row<h//16 and packed.get(col+row*width)==tile):
                raise ValueError(f'Tape mismatch for {kind} snapshot at {t}')
        compared += 1

    lo=hi=low=high=0
    symmetric=0
    left,bottom,w,h=frames[0]
    for t in range(33554433):
        x,y = int(point.real)+256,int(point.imag)+256
        if not (0<=x<512 and 0<=y<512):
            raise ValueError('Departure outside the independent tape')
        address = y*512+x
        if t in saved:
            for kind in saved[t]:
                if kind!='after':
                    compare(t,kind,layers)
        if t>gen.START and t%16384==0:
            counts[w*h//256]+=1
            all_sides[(25+2*symmetric)**2]+=1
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
        if not (-208-16*symmetric<=point.real<192+16*symmetric and
                -208-16*symmetric<=point.imag<192+16*symmetric):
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
    if (crossings!=[(27178147,192-75j,1),(27300928,8+192j,1j),(28522757,-209+80j,-1),
                    (31241946,25-209j,-1j),(32973459,208-37j,1)] or
            (point,heading,field[address],len(field)-field.count(0))!=(-34-138j,1j,10,141932) or
            (lo,hi,low,high)!=(-222,209,-213,204)):
        raise ValueError('Wrong frame crossings or final board')
    if (counts!={625:122,650:8,676:74,702:166,729:106,756:36} or
            all_sides!={625:122,729:354,841:36} or
            [sum(k*v for k,v in c.items()) for c in [all_sides,counts]]!=[364592,352496]):
        raise ValueError('Wrong margin totals')
    if tradeoff(counts)!=[387072,367092,357698,354836,352704,352496]:
        raise ValueError('Wrong bounded menu optima')
    if compared!=8210:
        raise ValueError(('Wrong coverage',compared))
    dense = b''.join(field[i*512+32:i*512+480] for i in range(32,464))
    if ((uses,len(values))!=(4786632,60917) or sha256(dense).hexdigest()!=
            '6ef0bb7b01e025dd0e66e81e717236529213ea7bd326a0f3c9b4ba0fbe6719ad'):
        raise ValueError('Unexpected final digest or reference count')
    print('Compared',compared,'tapes at',len(saved),'distinct clocks.')
    print('Nonempty tile references',uses,'from',len(values),'definitions.')
    print('Confirmed all five crossings and six bounded menu optima.')
    print('448 by 432 frame SHA-256',sha256(dense).hexdigest(),flush=True)
    if forecast:
        future(field,point,heading,step)


def tradeoff(counts):
    """Search the finite set of capacity menus justified by PilotThirtyTwo.Options."""
    levels = sorted(counts)
    return [min(sum(n*min(s for s in offer if s>=x) for x,n in counts.items())
                for offer in combinations(levels,k) if levels[-1] in offer)
            for k in range(1,len(levels)+1)]


def future(field,point,heading,step):
    """Continue numerically with independent margins, beyond the Lean proof."""
    west,east,south,north=-224,224,-224,208
    exits=[]
    counts=Counter()
    for t in range(33554432,41943040):
        x,y=int(point.real)+256,int(point.imag)+256
        if not (0<=x<512 and 0<=y<512):
            raise ValueError('Forecast left the larger grid')
        if not (west<=point.real<east and south<=point.imag<north):
            exits.append((t,point,heading))
            west-=16*(point.real<west)
            east+=16*(point.real>=east)
            south-=16*(point.imag<south)
            north+=16*(point.imag>=north)
        if (t+1)%16384==0:
            counts[(east-west)*(north-south)//256]+=1
        address=y*512+x
        c=field[address]
        field[address]=(c+1)%16
        heading*=step[c]
        point+=heading
    final=(int(point.imag)+256)*512+int(point.real)+256
    if (exits!=[(33628949,-225+98j,-1),(34893276,26+208j,1j),(36100430,63-225j,-1j),
                (37128923,224-87j,1),(41499109,-241+104j,-1)] or
            (point,heading,field[final],len(field)-field.count(0))!=(68-52j,-1j,15,175044) or
            counts!={756:4,783:77,812:74,841:63,870:266,899:28} or
            sum(k*v for k,v in counts.items())!=432978 or
            tradeoff(counts)!=[460288,446252,437262,434913,433086,432978]):
        raise ValueError('Unexpected projection')
    print('Numerical only. West, north, south, east, west at', [t for t,_,_ in exits],
          'with 432,978 tile slots. At 41,943,040 the ant is at (68, −52), south, '
          'phase 15, with 175,044 nonzero cells.')
    print('Numerical menu optima',tradeoff(counts))


def names():
    files = sorted(gen.OUT.glob('*.lean')) + [HERE/'PilotThirtyTwo.lean']
    result = []
    for path in files:
        text = path.read_text()
        namespace, = re.findall(r'^namespace (\S+)',text,re.M)
        result.extend(namespace+'.'+name for name in
                      re.findall(r'^theorem ([\w.]+)',text,re.M))
    if len(files)!=540 or len(result)!=8796 or len(result)!=len(set(result)):
        raise ValueError('Incorrect theorem inventory')
    return result


def kernel_replay(all_modules=False):
    """Recheck selected modules in the kernel, or every module added by the extension."""
    if all_modules:
        modules = ['PilotThirtyTwo']+['PilotThirtyTwo.'+p.stem for p in gen.OUT.glob('*.lean')]
        targets = ['PilotThirtyTwo']
    else:
        # Both pieces of each block that contains a change of frame.
        pieces = [f'Block{n}' for t in gen.EXITS for n in (t,(t//16384+1)*16384)]
        joins = ('Frames','Plans','Options','Aligned','East','Joined')
        modules = ['PilotThirtyTwo.'+n for n in (*joins,*gen.NAMES,*pieces)]
        targets = modules
    output = run(HERE,'lake','env','leanchecker','--verbose',*targets,
                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout
    print(output,end='')
    if sorted(re.findall(r'^replaying (\S+)',output,re.M))!=sorted(modules):
        raise ValueError('Wrong kernel replay coverage')
    if not all_modules:
        # leanchecker matches prefixes. Ask it directly to replay just the root file.
        run(HERE,'lake','env','lean','--stdin',
            input='import LeanChecker\n#eval replayFromImports `PilotThirtyTwo\n')
        print('replaying PilotThirtyTwo')


def audit(all_modules=False):
    run(HERE,'lake','build','PilotThirtyTwo')
    targets = names()
    check_axioms(HERE,['PilotThirtyTwo'],targets,EXAMPLES)
    csv = run(HERE,'lake','env','lean','--run','PilotThirtyTwoExport.lean',
              stdout=subprocess.PIPE).stdout
    if csv!='rule,clock,steps\nLLRRRLLLLLLRRLRL,100393112,33554432\n':
        raise ValueError('Wrong prefix export')
    print(len(targets),'axiom reports. Pilot export matches.',flush=True)
    kernel_replay(all_modules)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--forecast',action='store_true',help='also explore through 41,943,040')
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
