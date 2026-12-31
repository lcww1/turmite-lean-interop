"""Check every extension checkpoint, the frontier of each growing frame and the new proof."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import re
import subprocess

import generate_pilot_twenty_four as gen
from verify_sparse import HERE, check_axioms, run

from verify_pilot_eight import BLOCK_TYPE, LITERALS, PANEL, decode, unpack

EXAMPLES = """
namespace AtlasFrontier.PilotTwentyFour
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
attribute [local irreducible] walk
example : walk (ant band) blank 25165824 = checkpoint := reached
example (z : Cell) (hz : ¬grid5.Inside z) :
    ink (ant band) blank 25165824 z = 0 := outside z hz
example : Bridge172.Prior ↔ walk (ant band) checkpoint 75218944 =
    decode Bridge172.grid Bridge172.at100384768 := prior_iff
example (h : Remaining) : Classified band blank 100393112 172 1 true := conditional h
example : Fits rule grid0 ⟨2,1,0,0⟩ 23052416 :=
  (profile _ (by decide) _).mpr (by unfold Sub; decide)
example : ¬ Fits rule grid0 ⟨2,1,0,0⟩ 23052417 := fun h =>
  (by decide : ¬ (1:Nat) ≤ 0) ((profile _ (by decide) _).mp h).2.2.2
example : cost (fun n => slots small (least n)) = 282332 := totals.2.2.1
end AtlasFrontier.PilotTwentyFour
"""


def check_handoffs(expected,saved,values):
    """Check what each physical piece actually consumes, including the 16,777,216 checkpoint."""
    prior = (HERE/'PilotSixteen/SixteenData.lean').read_text()
    original = {name:unpack(h) for name,h in LITERALS.findall(prior)}
    (_,x,y,d,encoded), = [p for p in PANEL.findall(prior) if p[0]=='at16777216']
    original_end = int(x),int(y),d,encoded
    references = {key:key for key in values}
    joins,exits = [],[]
    ordinary = 0
    first = gen.START
    layer = 0
    cuts = sorted(set(range(first+16384,25165825,16384)) | set(gen.EXITS))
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
    if (ordinary!=504 or joins!=[419,432,447,463,471,476,494,521] or
            exits!=[422,466,491,493,512]):
        raise ValueError('Unexpected block handoff or tile count')
    print(f'Checked {ordinary} direct snapshot references, {sum(joins):,} nonempty tiles '
          f'at eight joins and {sum(exits):,} rekeyed tiles at the five exits.',flush=True)


def check_sources():
    """Rerun the packed generator and compare all proposed modules byte for byte."""
    expected = {name:text for name,text in gen.sources()}
    extras = {'Profile','Plans','Hidden','Aligned','West','Joined'}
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
                n = (16+gen.NAMES.index(name[4:]))*gen.UNIT
                kind = 'from'
            elif name.startswith('after'):
                n,kind = int(name[5:]),'after'
            else:
                n,kind = int(name[2:]),'at'
            if kind in saved[n]:
                raise ValueError(f'Duplicate snapshot at {n}')
            saved[n][kind] = (int(x),int(y),d,data)
            uses += data.count('.node v')
    if set(saved)!=set(range(16777216,25165825,1024))|set(gen.EXITS):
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
    aligned = Counter()
    hidden = []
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
    small_left,small_right,small_bottom,small_top=-176,160,-176,176
    symmetric=0
    left,bottom,w,h=frames[0]
    for t in range(25165825):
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
            aligned[(small_right-small_left)*(small_top-small_bottom)//256]+=1
            all_sides[(22+2*symmetric)*(23+2*symmetric)]+=1
        if t==gen.STOP:
            break
        if not (left<=point.real<left+w and bottom<=point.imag<bottom+h):
            crossings.append((t,point,heading))
            layers+=1
            compare(t,'after',layers)
            left,bottom,w,h=frames[layers]
        if not (-176-16*symmetric<=point.real<176+16*symmetric and
                -192-16*symmetric<=point.imag<176+16*symmetric):
            symmetric+=1
        if not (small_left<=point.real<small_right and small_bottom<=point.imag<small_top):
            hidden.append((t,point,heading))
            small_left-=16*(point.real<small_left)
            small_right+=16*(point.real>=small_right)
            small_bottom-=16*(point.imag<small_bottom)
            small_top+=16*(point.imag>=small_top)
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
    if (crossings!=[(t,complex(x,y),d) for (t,(x,y)),d in zip(gen.EXITS.items(),[-1,1,-1,1j,-1j])] or
            (point,heading,field[address],len(field)-field.count(0))!=(-132-140j,-1j,4,116600)):
        raise ValueError('Wrong frame crossings or final board')
    if (hidden!=[crossings[0],(17371007,160-13j,1),(18503910,51-177j,-1j),*crossings[1:]] or
            (lo,hi,low,high)!=(-195,186,-198,181)):
        raise ValueError('Wrong minimal tile boundaries')
    if (counts!={506:29,529:194,552:155,575:5,600:34,625:95} or
            aligned!={462:29,484:7,506:69,529:118,552:155,575:5,600:34,625:95} or
            [sum(k*v for k,v in c.items()) for c in [all_sides,counts,aligned]]
            !=[318142,285510,282332]):
        raise ValueError('Wrong margin totals')
    if compared!=8210:
        raise ValueError(('Wrong coverage',compared))
    dense = b''.join(field[i*512+48:i*512+448] for i in range(48,448))
    if ((uses,len(values))!=(3883097,60029) or sha256(dense).hexdigest()!=
            '423cf07a5941dcc0aacb86be3691220aaff3f4d91a8ec51c9dd4554792f5110e'):
        raise ValueError('Unexpected final digest or reference count')
    print('Compared',compared,'tapes at',len(saved),'distinct clocks.')
    print('Nonempty tile references',uses,'from',len(values),'definitions.')
    print('Confirmed all five crossings, both hidden exits and three cost minima.')
    print('400 by 400 frame SHA-256',sha256(dense).hexdigest(),flush=True)
    if forecast:
        future(field,point,heading,step)


def future(field,point,heading,step):
    """Continue numerically with independent margins, beyond the Lean proof."""
    west,east,south,north=-208,192,-208,192
    exits=[]
    counts=Counter()
    for t in range(25165824,33554432):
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
    if (exits!=[(27178147,192-75j,1),(27300928,8+192j,1j),(28522757,-209+80j,-1),
                (31241946,25-209j,-1j),(32973459,208-37j,1)] or
            (point,heading,field[final],len(field)-field.count(0))!=(-34-138j,1j,10,141932) or
            counts!={625:122,650:8,676:74,702:166,729:106,756:36} or
            sum(k*v for k,v in counts.items())!=352496):
        raise ValueError('Unexpected projection')
    print('Numerical only. East, north, west, south, east at', [t for t,_,_ in exits],
          'with 352,496 tile slots. At 33,554,432 the ant is at (−34, −138), north, '
          'phase 10, with 141,932 nonzero cells.')


def names():
    files = sorted(gen.OUT.glob('*.lean')) + [HERE/'PilotTwentyFour.lean']
    result = []
    for path in files:
        text = path.read_text()
        namespace, = re.findall(r'^namespace (\S+)',text,re.M)
        result.extend(namespace+'.'+name for name in
                      re.findall(r'^theorem ([\w.]+)',text,re.M))
    if len(files)!=541 or len(result)!=8805 or len(result)!=len(set(result)):
        raise ValueError('Incorrect theorem inventory')
    return result


def kernel_replay(all_modules=False):
    """Recheck selected modules in the kernel, or every module added by the extension."""
    if all_modules:
        modules = ['PilotTwentyFour']+['PilotTwentyFour.'+p.stem for p in gen.OUT.glob('*.lean')]
        targets = ['PilotTwentyFour']
    else:
        # Both pieces of each block that contains a change of frame.
        pieces = [f'Block{n}' for t in gen.EXITS for n in (t,(t//16384+1)*16384)]
        joins = ('Frames','Profile','Plans','Hidden','Aligned','West','Joined')
        modules = ['PilotTwentyFour.'+n for n in (*joins,*gen.NAMES,*pieces,'Block17383424','Block18513920')]
        targets = modules
    output = run(HERE,'lake','env','leanchecker','--verbose',*targets,
                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout
    print(output,end='')
    if sorted(re.findall(r'^replaying (\S+)',output,re.M))!=sorted(modules):
        raise ValueError('Wrong kernel replay coverage')
    if not all_modules:
        # leanchecker matches prefixes. Ask it directly to replay just the root file.
        run(HERE,'lake','env','lean','--stdin',
            input='import LeanChecker\n#eval replayFromImports `PilotTwentyFour\n')
        print('replaying PilotTwentyFour')


def audit(all_modules=False):
    run(HERE,'lake','build','PilotTwentyFour')
    targets = names()
    check_axioms(HERE,['PilotTwentyFour'],targets,EXAMPLES)
    csv = run(HERE,'lake','env','lean','--run','PilotTwentyFourExport.lean',
              stdout=subprocess.PIPE).stdout
    if csv!='rule,clock,steps\nLLRRRLLLLLLRRLRL,100393112,25165824\n':
        raise ValueError('Wrong prefix export')
    print(len(targets),'axiom reports. Pilot export matches.',flush=True)
    kernel_replay(all_modules)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--forecast',action='store_true',help='also explore through 33,554,432')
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
