"""Extend the 512-step control to 2^24. Compact the final tape by shifting west bound."""
from generate_mega8 import MEGA8, Checkpoints, checkpoints as prior, pack as rekey
from generate_octa import BITS, FACES, Plan, module, proposals, tiles
from generate_sparse import trie

MEGA16 = Plan(
    name='Mega16', prior='Mega8', start=MEGA8.stop, stop=16_777_216, step=512, block=16_384,
    initial=MEGA8.boxes[-1], compact=(-172,-152,320,320),
    exits=(8_589_584,8_895_449,9_090_459,9_518_838,11_655_661,13_126_051,
           13_420_056,13_606_286,16_306_905),
    landings=((4,136,0),(-137,28,3),(120,19,1),(-19,-121,2),(-153,12,3),
              (136,37,1),(-14,152,0),(-29,-137,2),(-169,28,3)),
    margins=((0,0,0,1),(1,0,0,0),(0,1,0,0),(0,0,1,0),(1,0,0,0),
             (0,1,0,0),(0,0,0,1),(0,0,1,0),(1,0,0,0)),
)


def unpack(board,origin):
    """Read the nonzero cells of a dictionary of packed tiles at a physical origin."""
    x,y = origin[:2]
    tape = {}
    for (i,j),v in board.items():
        if not 0<v<1<<(256*BITS):
            raise ValueError('Invalid tile')
        for n in range(256):
            c = (v>>(BITS*n)) & ((1<<BITS)-1)
            if c:
                tape[x+16*i+n%16,y+16*j+n//16] = c
    return tape


def pack(box,board):
    # Only the smaller endpoint moves the 16 by 16 tile lattice.
    if box==MEGA16.compact:
        return tiles(box,unpack(board,MEGA16.initial))
    return rekey(box,board,MEGA16)


def literal(box,bits,pose,board,sparse):
    if bits!=BITS or not sparse:
        raise ValueError('Expected a sparse four-bit snapshot')
    x,y,h = pose
    return f'⟨({x},{y}),.{FACES[h]},{trie(pack(box,board))}⟩'


def checkpoints():
    pose,board = prior()[MEGA16.start]
    return Checkpoints((pose,unpack(board,MEGA8.initial)),MEGA16)


def join(name,parts):
    if len(parts)==1:
        return parts[0]
    i = len(parts)//2
    return f'({name} {join(name,parts[:i])} {join(name,parts[i:])})'


def compact_module(text,plan=MEGA16):
    """Check the old and new tapes in adjacent 16-row strips before joining the facts."""
    strips = []
    checks = []
    for j in range(0,plan.boxes[-1][3],16):
        strips.append(f'rows{j}')
        checks.append(f'theorem rows{j} : Repack.equalRows grid at{plan.stop} tight reduced {j} 16 = true := by decide +kernel')
    body = '\n'.join([line for line in text.splitlines() if line.startswith(('def tight ', 'def reduced '))])
    body += '\n\n'+'\n'.join(checks)
    body += f'''

attribute [local irreducible] Repack.equalRows

theorem rows : Repack.equalRows grid at{plan.stop} tight reduced 0 grid.height = true := by
  have h :=
    {join('Repack.joinEq',strips)}
  exact h

theorem repacked : Octa.Repack.check grid at{plan.stop} tight reduced = true :=
  Repack.check (by decide +kernel) rows

theorem same_state : decode grid at{plan.stop} = decode tight reduced :=
  Octa.Repack.decode_eq repacked
'''
    return module(plan,[plan.name+'.Shared','Repack'],body,
                  f'A {plan.compact[2]}-column encoding of the final state, verified on the full {plan.boxes[-1][2]}-column frame.')


def generated(saved=None):
    for path,text in proposals(MEGA16,checkpoints() if saved is None else saved,
                               pack=pack,literal=literal):
        yield path,compact_module(text) if path.name=='Compact.lean' else text


if __name__=='__main__':
    for path,text in generated():
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
