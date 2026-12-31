"""Check the first 64 period-172 candidate blocks, including all 1,024 saved boards."""
from hashlib import sha256
import re
import subprocess

from generate_pilot172 import FRAME, STOP, WORD, sources
from verify_sparse import HERE, check_axioms, run

EXAMPLES = '''
namespace AtlasFrontier.Pilot172
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
attribute [local irreducible] walk
example : walk (ant band) blank 1048576 = checkpoint := reached
example (z : Cell) (hz : ¬LLRRRLLLLLLRRLRL.frame.Inside z) :
    ink (ant band) blank 1048576 z = 0 := outside z hz
example : pos (ant band) blank 1048576 = (68,-48) ∧
    dir (ant band) blank 1048576 = .north ∧ old (ant band) blank 1048576 = 5 := pose
example : Bridge172.Prior ↔ walk (ant band) checkpoint 99336192 =
    decode Bridge172.grid Bridge172.at100384768 := prior_iff
example (h : Remaining) : Classified band blank 100393112 172 1 true := conditional h
end AtlasFrontier.Pilot172
'''


def decode(text, values):
    """Read a serialized tree by key. The generator instead writes by splitting dictionary keys."""
    tokens = iter(re.findall(r'\.node|\.empty|val\d+|\b0\b', text))
    tiles = {}

    def visit(key, step):
        op = next(tokens)
        if op == '.empty':
            return
        if op != '.node':
            raise ValueError('Malformed node')
        v = values[next(tokens)]
        if v:
            tiles[key] = v
        visit(key+step,step*2)
        visit(key+2*step,step*2)

    visit(0,1)
    if next(tokens,None) is not None:
        raise ValueError('Unexpected trailing node')
    return tiles


def next_frame(cells, site, direction):
    """Numerical planning only. No move of this proposed extension enters the schedule."""
    _,x0,y0,width,height = FRAME
    exit_info = None
    for t in range(STOP,2*STOP):
        dx,dy = site.real-x0,site.imag-y0
        if not (0 <= dx < width and 0 <= dy < height) and exit_info is None:
            exit_info = (t,site,direction)
        if not (-16 <= dx < width+16 and -16 <= dy < height+16):
            raise ValueError('The proposed padded frame is too small')
        phase = cells.get(site,0)
        cells[site] = (phase+1)%len(WORD)
        direction *= 1j if WORD[phase] == 'L' else -1j
        site += direction
    if exit_info != (1289317,-81-48j,-1) or (site,direction,cells[site]) != (56+8j,1j,3):
        raise ValueError('Unexpected projection at the next frame change')
    print('Numerical only: first exit at 1,289,317. One extra tile per side fits through 2,097,152.')


def replay(text):
    """A separate physical walk updates individual cells using complex headings."""
    values = {name:int(n,16) for name,n in
              re.findall(r'^def (val\d+) : Nat := (0x[0-9a-f]+)$',text,re.M)}
    values['0'] = 0
    saved = {int(t):(complex(int(x),int(y)),d,board) for t,x,y,d,board in
             re.findall(r'^def at(\d+) : Snapshot := ⟨\((-?\d+),(-?\d+)\),\.(\w+),(.+)⟩$',
                        text,re.M)}
    if sorted(saved) != list(range(1024,STOP+1,1024)):
        raise ValueError('Wrong checkpoint inventory')
    _,x0,y0,width,height = FRAME
    site, direction = 0j, 1j
    cells, tiles = {}, {}
    labels = {1j:'north',1:'east',-1j:'south',-1:'west'}
    for step in range(1,STOP+1):
        p = cells.get(site,0)
        value = (p+1)%len(WORD)
        if value:
            cells[site] = value
        else:
            del cells[site]
        # Encode the updated cell for comparison only. The walk reads cells.
        x,y = int(site.real)-x0,int(site.imag)-y0
        if not (0 <= x < width and 0 <= y < height):
            raise ValueError('Out-of-frame departure')
        key = (y//16)*((width+15)//16) + x//16
        offset = 4*(16*(y%16)+x%16)
        tile = (tiles.get(key,0) & ~(15 << offset)) | (value << offset)
        if tile:
            tiles[key] = tile
        else:
            tiles.pop(key,None)
        direction *= 1j if WORD[p] == 'L' else -1j
        site += direction
        if step in saved:
            z,d,board = saved[step]
            if (site,labels[direction]) != (z,d) or decode(board,values) != tiles:
                raise ValueError(f'Wrong complete state at {step}')
    if (site,direction,cells[site],len(cells)) != (68-48j,1j,5,21013):
        raise ValueError('Unexpected terminal state')
    tape = bytes(cells.get(complex(x,y),0) for y in range(y0,y0+height)
                 for x in range(x0,x0+width))
    print('Compared',len(saved),'whole states. Dense frame SHA-256',sha256(tape).hexdigest(),
          flush=True)
    next_frame(cells,site,direction)


def audit():
    expected = dict(sources())
    files = set((HERE/'Pilot172').rglob('*.lean'))
    if len(files) != 66 or set(expected) != files or STOP != 1048576:
        raise ValueError('Unexpected list of replay modules')
    for path, text in expected.items():
        if path.read_text() != text:
            raise ValueError(f'Generated source mismatch in {path}')
    replay('\n'.join(expected.values()))
    files.add(HERE/'Pilot172.lean')
    names = []
    for f in sorted(files):
        text = f.read_text()
        namespace, = re.findall(r'^namespace (\S+)',text,re.M)
        names += [f'{namespace}.{name}' for name in re.findall(r'^theorem (\w+)',text,re.M)]
    run(HERE,'lake','build','Pilot172')
    check_axioms(HERE,['Pilot172'],names,EXAMPLES)
    csv = run(HERE,'lake','env','lean','--run','Pilot172Export.lean',stdout=subprocess.PIPE).stdout
    if csv != f'rule,clock,steps\n{WORD},100393112,1048576\n':
        raise ValueError('Wrong prefix export')
    print(len(names),'axiom reports. Pilot export matches.',flush=True)
    return sorted('.'.join(f.relative_to(HERE).with_suffix('').parts) for f in files)


def main():
    modules = audit()
    output = run(HERE,'lake','env','leanchecker','--verbose','Pilot172',
                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout
    print(output,end='')
    if sorted(re.findall(r'^replaying (\S+)',output,re.M)) != modules:
        raise ValueError('Wrong kernel replay coverage')
    print(len(modules),'modules replayed.')
    print('Remaining condition: 99,336,192 moves to the exact proposed suffix state.')


if __name__ == '__main__':
    main()
