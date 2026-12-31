"""Check every extension checkpoint, the frontier of each symmetric frame and the new proof."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import re
import subprocess

import generate_pilot_eight as gen
from verify_sparse import HERE, check_axioms, run

EXAMPLES = '''
namespace AtlasFrontier.PilotEight
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
attribute [local irreducible] walk
example : walk (ant band) blank 8388608 = checkpoint := reached
example (z : Cell) (hz : ¬grid5.Inside z) :
    ink (ant band) blank 8388608 z = 0 := outside z hz
example : Bridge172.Prior ↔ walk (ant band) checkpoint 91996160 =
    decode Bridge172.grid Bridge172.at100384768 := prior_iff
example (h : Remaining) : Classified band blank 100393112 172 1 true := conditional h
example (n : Nat) : Fits rule 0 n ↔ n ≤ 1289317 := west0.horizon n
example (i : Nat) (hi : i < 8292045) : (pos rule blank 8292045).1 < (pos rule blank i).1 :=
  west4.first_x i hi
example : Fits rule 4 8292045 := (profile _ (by decide) _).mpr (by decide)
example : ¬ Fits rule 4 8292046 := fun h =>
  (by decide : ¬ radius 8292046 ≤ 4) ((profile _ (by decide) _).mp h)
end AtlasFrontier.PilotEight
'''

TOKEN = re.compile(r'\.node|\.empty|v[A-Za-z]+\d+|\b0\b')
PANEL = re.compile(r'^def (at\d+|after\d+|from[A-Za-z]+) : Snapshot := '
                   r'⟨\((-?\d+),(-?\d+)\),\.(\w+),(.+)⟩$', re.M)
LITERALS = re.compile(r'^def (v[A-Za-z]+\d+) : Nat := (0x[0-9a-f]+)$',re.M)
NIBBLES = tuple(bytes((i % 16, i // 16)) for i in range(256))


def unpack(hexadecimal):
    """Read two little-endian phases per byte, without using the generator's shift logic."""
    encoded = int(hexadecimal,16).to_bytes(128,'little')
    return b''.join(NIBBLES[b] for b in encoded)


def decode(encoded, tiles):
    """Recover the key of each nonzero value by following its trie path."""
    tokens = iter(TOKEN.findall(encoded))
    result = {}

    def visit(key,step):
        token = next(tokens)
        if token == '.empty':
            return
        if token != '.node':
            raise ValueError('Expected an internal node')
        ref = next(tokens)
        if ref != '0':
            result[key] = tiles[ref]
        visit(key+step, 2*step)
        visit(key+2*step, 2*step)

    visit(0,1)
    if next(tokens,None) is not None:
        raise ValueError('Trailing nodes in trie')
    return result


BLOCK_TYPE = re.compile(r'^theorem block(\d+) : Segment grid(\d+) rule (\w+) at(\d+) (\d+) :=$',re.M)


def check_handoffs(expected,saved,values):
    """Check what each physical piece actually consumes, including the original pilot."""
    prior = (HERE/'Pilot172/LLRRRLLLLLLRRLRL/Shared.lean').read_text()
    original = {name:unpack(h) for name,h in LITERALS.findall(prior)}
    (_,x,y,d,encoded), = [p for p in PANEL.findall(prior) if p[0]=='at1048576']
    original_end = int(x),int(y),d,encoded
    references = {key:key for key in values}
    joins,exits = [],[]
    ordinary = 0
    first = 1048576
    layer = 0
    cuts = sorted(set(range(first+16384,8388609,16384)) | set(gen.EXITS))
    for end in cuts:
        (decl,grid,source,target,length), = BLOCK_TYPE.findall(expected[f'Block{end}'])
        before = original_end if first==1048576 else saved[first]['at']
        if first%1048576==0:
            want = 'from'+gen.NAMES[len(joins)]
            after = saved[first]['from']
            left = decode(before[3],original if first==1048576 else values)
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
    if ordinary!=441 or joins!=[104,145,169,189,214,240,272] or exits!=[109,152,176,235,299]:
        raise ValueError('Unexpected block handoff or tile count')
    print(f'Checked {ordinary} direct snapshot references, {sum(joins):,} nonempty tiles '
          f'at seven joins and {sum(exits):,} rekeyed tiles at five exits.',flush=True)


def check_sources():
    """Rerun the packed generator and compare all proposed modules byte for byte."""
    expected = {name:text for name,text in gen.sources()}
    extras = {'Profile','West','Joined'}
    if (len(expected)!=468 or {p.stem for p in gen.OUT.glob('*.lean')}!=set(expected)|extras or
            sum(n.startswith('Block') for n in expected)!=453 or
            sum(text.count('theorem part') for text in expected.values())!=7173):
        raise ValueError('Incorrect module, block or interval count')
    for name,text in expected.items():
        if (gen.OUT/(name+'.lean')).read_bytes()!=text.encode():
            raise ValueError(f'Incorrect generated text for {name}')
    print('Matched 468 generated files, 453 physical block pieces and 7,173 checked intervals.',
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
                n = (1+gen.NAMES.index(name[4:]))*gen.UNIT
                kind = 'from'
            elif name.startswith('after'):
                n,kind = int(name[5:]),'after'
            else:
                n,kind = int(name[2:]),'at'
            if kind in saved[n]:
                raise ValueError(f'Duplicate snapshot at {n}')
            saved[n][kind] = (int(x),int(y),d,data)
            uses += data.count('.node v')
    if set(saved)!=set(range(1048576,8388609,1024))|set(gen.EXITS):
        raise ValueError('Unexpected checkpoint times')
    for n,batch in saved.items():
        kinds = set()
        if n>1048576:
            kinds.add('at')
        if n in gen.EXITS:
            kinds.add('after')
        if n%1048576==0 and n<8388608:
            kinds.add('from')
        if set(batch)!=kinds:
            raise ValueError('Faulty reuse at '+str(n))

    check_handoffs(expected,saved,values)
    word = 'LLRRRLLLLLLRRLRL'
    faces = {1j:'north',1:'east',-1j:'south',-1:'west'}
    step = [1j if c=='L' else -1j for c in word]
    # Flat tape with a spare 16-cell margin for the optional forecast.
    field = bytearray(352*368)
    tiles = {}
    point,heading = 0j,1j
    layers,compared = 0,0
    crossings = []
    counts = Counter()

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
            col,row = i+k-6,j+k-6
            if not (0<=col<width and 0<=row<width+1 and packed[col+row*width]==tile):
                raise ValueError(f'Tape mismatch for {kind} snapshot at {t}')
        compared += 1

    for t in range(8388609):
        x,y = int(point.real)+176,int(point.imag)+192
        address = y*352+x
        if t in saved:
            for kind in saved[t]:
                if kind!='after':
                    compare(t,kind,layers)
        if t>1048576 and t%16384==0:
            counts[layers]+=1
        if not (96-layers*16<=x<256+layers*16 and 96-layers*16<=y<272+layers*16):
            crossings.append((t,point,heading))
            layers+=1
            compare(t,'after',layers)
        if t==8388608:
            break
        if not (0<=x<352 and 0<=y<368):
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
    if (crossings!=[(t,complex(x,y),-1) for t,(x,y) in gen.EXITS.items()] or
            (point,heading,field[address],len(field)-field.count(0))!=(-76-86j,1j,7,66916)):
        raise ValueError('Wrong frame crossings or final board')
    if compared!=7185 or [counts[i] for i in range(6)]!=[14,65,97,135,131,6]:
        raise ValueError('Wrong profile or coverage')
    dense = b''.join(field[i*352+16:i*352+336] for i in range(16,352))
    if ((uses,len(values))!=(1473516,50156) or
            sha256(dense).hexdigest()!='8a29903acd8a46996119437df2f5f3d61f70cf860d6eeb3dda3f7e98a8a8c720'):
        raise ValueError('Unexpected storage totals or final dense frame digest')
    print('Compared',compared,'tapes at',len(saved),'distinct clocks.')
    print('Nonempty tile references',uses,'from',len(values),'definitions.')
    print('320 by 336 frame SHA-256',sha256(dense).hexdigest(),flush=True)
    if forecast:
        future(field,point,heading,step)


def future(field,point,heading,step):
    """A numerical next-stage projection. It is outside the Lean claims."""
    exit_info = None
    for t in range(8388608,16777216):
        x,y = int(point.real)+176,int(point.imag)+192
        if not (0<=x<352 and 0<=y<368):
            raise ValueError('Forecast left the larger grid')
        if exit_info is None and not (16<=x<336 and 16<=y<352):
            exit_info = (t,point,heading)
        address = y*352+x
        c=field[address]
        field[address]=(c+1)%16
        heading*=step[c]
        point+=heading
    final = (int(point.imag)+192)*352+int(point.real)+176
    if (exit_info!=(12247105,-161+84j,-1) or
            (point,heading,field[final],len(field)-field.count(0))!=(-114+2j,1j,13,90876)):
        raise ValueError('Unexpected projection')
    print('Numerical only. First exit at 12,247,105. One additional tile per side '
          'fits through 16,777,216 at (-114, 2), north, phase 13, with 90,876 nonzero cells.')


def names():
    files = sorted(gen.OUT.glob('*.lean')) + [HERE/'PilotEight.lean']
    result = []
    for path in files:
        text = path.read_text()
        namespace, = re.findall(r'^namespace (\S+)',text,re.M)
        result.extend(namespace+'.'+name for name in
                      re.findall(r'^theorem ([\w.]+)',text,re.M))
    if len(files)!=472 or len(result)!=7683 or len(result)!=len(set(result)):
        raise ValueError('Incorrect theorem inventory')
    return result


def kernel_replay(all_modules=False):
    """Recheck selected modules in the kernel, or every module added by the extension."""
    if all_modules:
        modules = ['PilotEight']+['PilotEight.'+p.stem for p in gen.OUT.glob('*.lean')]
        targets = ['PilotEight']
    else:
        # Both pieces of each block that contains a change of frame.
        pieces = [f'Block{n}' for t in gen.EXITS for n in (t,(t//16384+1)*16384)]
        modules = ['PilotEight.'+n for n in ('Frames','Profile','West','Joined',*gen.NAMES,*pieces)]
        targets = modules
    output = run(HERE,'lake','env','leanchecker','--verbose',*targets,
                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout
    print(output,end='')
    if sorted(re.findall(r'^replaying (\S+)',output,re.M))!=sorted(modules):
        raise ValueError('Wrong kernel replay coverage')
    if not all_modules:
        # leanchecker matches prefixes. Ask it directly to replay just the root file.
        run(HERE,'lake','env','lean','--stdin',
            input='import LeanChecker\n#eval replayFromImports `PilotEight\n')
        print('replaying PilotEight')


def audit(all_modules=False):
    run(HERE,'lake','build','PilotEight')
    targets = names()
    check_axioms(HERE,['PilotEight'],targets,EXAMPLES)
    csv = run(HERE,'lake','env','lean','--run','PilotEightExport.lean',
              stdout=subprocess.PIPE).stdout
    if csv!='rule,clock,steps\nLLRRRLLLLLLRRLRL,100393112,8388608\n':
        raise ValueError('Wrong prefix export')
    print(len(targets),'axiom reports. Pilot export matches.',flush=True)
    kernel_replay(all_modules)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--forecast',action='store_true',help='also explore through 16,777,216')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--replay-only',action='store_true',help='source and Python checks only, skip Lean')
    mode.add_argument('--all-modules',action='store_true',
                      help='also replay every proof module instead of the selected 22')
    options=parser.parse_args()
    replay(check_sources(), options.forecast)
    if options.replay_only:
        print('Python checks only. No proof build or kernel verification requested.')
    else:
        audit(options.all_modules)
