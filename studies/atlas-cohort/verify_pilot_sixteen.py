"""Check every extension checkpoint, the frontier of each symmetric frame and the new proof."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import re
import subprocess

import generate_pilot_sixteen as gen
from verify_sparse import HERE, check_axioms, run

from verify_pilot_eight import BLOCK_TYPE, LITERALS, PANEL, decode, unpack
from generate_pilot_eight import EXITS as PREVIOUS

EXAMPLES = """
namespace AtlasFrontier.PilotSixteen
open TurmiteInterop TurmiteInterop.SparseReplay
open PilotEight (Fits)
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
attribute [local irreducible] walk
example : walk (ant band) blank 16777216 = checkpoint := reached
example (z : Cell) (hz : ¬grid6.Inside z) :
    ink (ant band) blank 16777216 z = 0 := outside z hz
example : Bridge172.Prior ↔ walk (ant band) checkpoint 83607552 =
    decode Bridge172.grid Bridge172.at100384768 := prior_iff
example (h : Remaining) : Classified band blank 100393112 172 1 true := conditional h
example (n : Nat) : Fits rule 5 n ↔ n ≤ 12247105 := west5.horizon n
example (i : Nat) (hi : i < 12247105) : (pos rule blank 12247105).1 < (pos rule blank i).1 :=
  west5.first_x i hi
example : Holds rule ⟨1,0,0,0⟩ 15566608 :=
  (evidence.fits _ _ (by decide)).mpr (by decide)
example : ¬ Holds rule ⟨1,0,0,0⟩ 15566609 := fun h =>
  (by decide : ¬ (1:Nat) ≤ 0) (((evidence.fits _ _ (by decide)).mp h).2 (by decide))
example : capacity needed = 222411 := totals.2.2.2.2.1
end AtlasFrontier.PilotSixteen
"""


def check_handoffs(expected,saved,values):
    """Check what each physical piece actually consumes, including the 8,388,608 checkpoint."""
    prior = (HERE/'PilotEight/EightData.lean').read_text()
    original = {name:unpack(h) for name,h in LITERALS.findall(prior)}
    (_,x,y,d,encoded), = [p for p in PANEL.findall(prior) if p[0]=='at8388608']
    original_end = int(x),int(y),d,encoded
    references = {key:key for key in values}
    joins,exits = [],[]
    ordinary = 0
    first = gen.START
    layer = 5
    cuts = sorted(set(range(first+16384,16777217,16384)) | set(gen.EXITS))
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
            width = 10+2*layer
            left = decode(before[3],references)
            # One tile on each side. The same literal names must occur at their shifted keys.
            shifted = {(k//width+1)*(width+2)+k%width+1:v for k,v in left.items()}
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
    if ordinary!=504 or joins!=[308,325,335,340,365,377,386,404] or exits!=[358]:
        raise ValueError('Unexpected block handoff or tile count')
    print(f'Checked {ordinary} direct snapshot references, {sum(joins):,} nonempty tiles '
          f'at eight joins and {sum(exits):,} rekeyed tiles at the west exit.',flush=True)


def check_sources():
    """Rerun the packed generator and compare all proposed modules byte for byte."""
    expected = {name:text for name,text in gen.sources()}
    extras = {'Capacity','Margins','North','Bounds','West','Joined'}
    if (len(expected)!=530 or {p.stem for p in gen.OUT.glob('*.lean')}!=set(expected)|extras or
            sum(n.startswith('Block') for n in expected)!=513 or
            sum(text.count('theorem part') for text in expected.values())!=8193):
        raise ValueError('Incorrect module, block or interval count')
    for name,text in expected.items():
        if (gen.OUT/(name+'.lean')).read_bytes()!=text.encode():
            raise ValueError(f'Incorrect generated text for {name}')
    print('Matched 530 generated files, 513 physical block pieces and 8,193 checked intervals.',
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
                n = (8+gen.NAMES.index(name[4:]))*gen.UNIT
                kind = 'from'
            elif name.startswith('after'):
                n,kind = int(name[5:]),'after'
            else:
                n,kind = int(name[2:]),'at'
            if kind in saved[n]:
                raise ValueError(f'Duplicate snapshot at {n}')
            saved[n][kind] = (int(x),int(y),d,data)
            uses += data.count('.node v')
    if set(saved)!=set(range(8388608,16777217,1024))|set(gen.EXITS):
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
    # Flat tape with a spare 32-cell margin for the optional forecast.
    field = bytearray(416*432)
    tiles = {}
    point,heading = 0j,1j
    layers,compared = 0,0
    crossings = []
    counts = Counter()
    slots = Counter()

    def compare(t,kind,k):
        nonlocal compared
        a,b,face,encoded = saved[t][kind]
        if point!=complex(a,b) or faces[heading]!=face:
            raise ValueError(f'Pose mismatch for {kind} snapshot at {t}')
        packed = decode(encoded,values)
        width = 10+2*k
        if len(packed)!=len(tiles):
            raise ValueError(f'Wrong tile count for {kind} snapshot at {t}')
        for (i,j),tile in tiles.items():
            col,row = i+k-8,j+k-8
            if not (0<=col<width and 0<=row<width+1 and packed.get(col+row*width)==tile):
                raise ValueError(f'Tape mismatch for {kind} snapshot at {t}')
        compared += 1

    north=None
    lo=hi=low=high=0
    for t in range(16777217):
        if north is None and point.imag>=160:
            north=(t,point,heading)
        lo,hi=min(lo,point.real),max(hi,point.real)
        low,high=min(low,point.imag),max(high,point.imag)
        x,y = int(point.real)+208,int(point.imag)+224
        address = y*416+x
        if t in saved:
            for kind in saved[t]:
                if kind!='after':
                    compare(t,kind,layers)
        if t>gen.START and t%16384==0:
            counts[layers]+=1
            # Block endpoints do not coincide with any crossing in this example.
            slots[(20+(lo < -160))*(21+(high >= 160))]+=1
        if not (128-layers*16<=x<288+layers*16 and 128-layers*16<=y<304+layers*16):
            crossings.append((t,point,heading))
            layers+=1
            if t>=gen.START:
                compare(t,'after',layers)
        if t==gen.STOP:
            break
        if not (0<=x<416 and 0<=y<432):
            raise ValueError('Departure outside the independent tape')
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
    if (crossings!=[(t,complex(x,y),-1) for t,(x,y) in {**PREVIOUS,**gen.EXITS}.items()] or
            (point,heading,field[address],len(field)-field.count(0))!=(-114+2j,1j,13,90876)):
        raise ValueError('Wrong frame crossings or final board')
    if (slots!={420:235,441:203,462:74} or sum(k*v for k,v in slots.items())!=222411
            or sum((10+2*k)*(11+2*k)*v for k,v in counts.items())!=238862):
        raise ValueError('Incorrect asymmetric or symmetric capacity')
    if north!=(15566608,-22+160j,1j) or (lo,hi,low,high)!=(-174,154,-176,164):
        raise ValueError('Wrong asymmetric bounds')
    if compared!=8202 or counts!={5:235,6:277}:
        raise ValueError(('Wrong profile or coverage',compared,counts))
    dense = b''.join(field[i*416+32:i*416+384] for i in range(32,400))
    if ((uses,len(values))!=(2972493,58897) or sha256(dense).hexdigest()!=
            '11d885a93b65c747b4210302b1d64b5c6289ab58dbdd7b26c4a0d72bc6e76323'):
        raise ValueError('Incorrect final digest or sharing totals')
    print('Compared',compared,'tapes at',len(saved),'distinct clocks.')
    print('Nonempty tile references',uses,'from',len(values),'definitions.')
    print('Confirmed independent margin counts and first north landing at 15,566,608.')
    print('352 by 368 frame SHA-256',sha256(dense).hexdigest(),flush=True)
    if forecast:
        future(field,point,heading,step)


def future(field,point,heading,step):
    """A numerical next-stage projection. It is outside the Lean claims."""
    exits=[]
    margin=32
    west,east,south,north=32,384,32,400
    extra=[]
    costs=Counter()
    symmetric=0
    for t in range(16777216,25165824):
        x,y=int(point.real)+208,int(point.imag)+224
        if not (0<=x<416 and 0<=y<432):
            raise ValueError('Forecast left the larger grid')
        if not (margin<=x<416-margin and margin<=y<432-margin):
            exits.append((t,point,heading))
            margin-=16
        if not (west<=x<east and south<=y<north):
            extra.append((t,point,heading))
            west-=16*(x<west)
            east+=16*(x>=east)
            south-=16*(y<south)
            north+=16*(y>=north)
        if (t+1)%16384==0:
            costs[(east-west)*(north-south)//256]+=1
            symmetric+=(416-2*margin)*(432-2*margin)//256
        address=y*416+x
        c=field[address]
        field[address]=(c+1)%16
        heading*=step[c]
        point+=heading
    final=(int(point.imag)+224)*416+int(point.real)+208
    if exits!=[(17252713,-177+68j,-1),(22982141,-193+80j,-1)] or (
            point,heading,field[final],len(field)-field.count(0))!=(-132-140j,-1j,4,116600):
        raise ValueError('Unexpected projection')
    if (extra!=[exits[0],(20437979,176-85j,1),exits[1],(23052416,8+176j,1j),
                (23622218,41-193j,-1j)] or costs!={506:29,529:194,552:155,575:5,600:34,625:95} or
            sum(k*v for k,v in costs.items())!=285510 or symmetric!=318142):
        raise ValueError('Unexpected independent margin projection')
    print('Numerical only. Two further west exits at 17,252,713 and 22,982,141. '
          'At 25,165,824 the ant is at (−132, −140), south, phase 4, with 116,600 nonzero cells.')
    print('Adding margins independently gives west, east, west, north, south at',
          [t for t,_,_ in extra], 'with 285,510 slots versus 318,142 for symmetric growth.')


def names():
    files = sorted(gen.OUT.glob('*.lean')) + [HERE/'PilotSixteen.lean']
    result = []
    for path in files:
        text = path.read_text()
        namespace, = re.findall(r'^namespace (\S+)',text,re.M)
        result.extend(namespace+'.'+name for name in
                      re.findall(r'^theorem ([\w.]+)',text,re.M))
    if len(files)!=537 or len(result)!=8766 or len(result)!=len(set(result)):
        raise ValueError('Incorrect theorem inventory')
    return result


def kernel_replay(all_modules=False):
    """Recheck selected modules in the kernel, or every module added by the extension."""
    if all_modules:
        modules = ['PilotSixteen']+['PilotSixteen.'+p.stem for p in gen.OUT.glob('*.lean')]
        targets = ['PilotSixteen']
    else:
        # Both pieces of each block that contains a change of frame.
        pieces = [f'Block{n}' for t in gen.EXITS for n in (t,(t//16384+1)*16384)]
        joins = ('Frames','Capacity','Margins','North','Bounds','West','Joined')
        modules = ['PilotSixteen.'+n for n in (*joins,*gen.NAMES,*pieces,'Block15581184')]
        targets = modules
    output = run(HERE,'lake','env','leanchecker','--verbose',*targets,
                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout
    print(output,end='')
    if sorted(re.findall(r'^replaying (\S+)',output,re.M))!=sorted(modules):
        raise ValueError('Wrong kernel replay coverage')
    if not all_modules:
        # leanchecker matches prefixes. Ask it directly to replay just the root file.
        run(HERE,'lake','env','lean','--stdin',
            input='import LeanChecker\n#eval replayFromImports `PilotSixteen\n')
        print('replaying PilotSixteen')


def audit(all_modules=False):
    run(HERE,'lake','build','PilotSixteen')
    targets = names()
    check_axioms(HERE,['PilotSixteen'],targets,EXAMPLES)
    csv = run(HERE,'lake','env','lean','--run','PilotSixteenExport.lean',
              stdout=subprocess.PIPE).stdout
    if csv!='rule,clock,steps\nLLRRRLLLLLLRRLRL,100393112,16777216\n':
        raise ValueError('Wrong prefix export')
    print(len(targets),'axiom reports. Pilot export matches.',flush=True)
    kernel_replay(all_modules)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--forecast',action='store_true',help='also explore through 25,165,824')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--replay-only',action='store_true',help='source and Python checks only, skip Lean')
    mode.add_argument('--all-modules',action='store_true',
                      help='also replay every proof module instead of the selected 19')
    options=parser.parse_args()
    replay(check_sources(), options.forecast)
    if options.replay_only:
        print('Python checks only. No proof build or kernel verification requested.')
    else:
        audit(options.all_modules)
