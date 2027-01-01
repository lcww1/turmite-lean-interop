"""Check every 1,024-move board of the period-264 blank prefix."""
import argparse
import re

from generate_loss_pilot import NS, generate, N, STEP, BLOCK
from verify_frontier import HERE, run, check_axioms
from scan_waits import require


def boards():
    # Parse the literal Lean snapshots without using the generator's trie encoder.
    found = {}
    for src in (HERE/'LossPilot').glob('*.lean'):
        code = src.read_text()
        tiles = {n:int(t,16) for n,t in re.findall(r'private def (tile\d+) : Nat := (0x\w+)', code)}
        tiles['0'] = 0
        for t,x,y,d,board in re.findall(
                r'def at(\d+) : Snapshot := ⟨\((-?\d+),(-?\d+)\),\.(\w+),(.+)⟩', code):
            parts = iter(board.replace('(','').replace(')','').split())
            values = {}

            def visit(k,step):
                kind = next(parts)
                if kind=='.empty':
                    return
                require(kind=='.node',kind)
                value = tiles[next(parts)]
                if value:
                    require(k<90 and value.bit_length()<=1024, (t,k))
                    values[k] = value
                visit(k+step,2*step)
                visit(k+2*step,2*step)
            visit(0,1)
            require(next(parts,None) is None and int(t) not in found, t)
            found[int(t)] = (int(x),int(y),d,values)
    require(sorted(found)==list(range(STEP,N+1,STEP)), 'times')
    return found


def compare():
    saved = boards()
    # Flat byte board, north is +160. Read and increment before departure.
    word = 'LLLRLRLRLLRRLLRL'
    tape = bytearray(160*144)
    pos = 96+160*64
    heading = 0
    packed = {}
    for t in range(1,N+1):
        y,x = divmod(pos,160)
        phase = tape[pos]
        heading = (heading+(1 if word[phase]=='R' else -1)) & 3
        tape[pos] = (phase+1) & 15
        k = x//16+10*(y//16)
        packed[k] = packed.get(k,0) ^ ((phase^tape[pos]) << (4*((y&15)*16+(x&15))))
        if not packed[k]:
            del packed[k]
        require(not (x==0 and heading==3 or x==159 and heading==1), t)
        pos += (160,1,-160,-1)[heading]
        require(0<=pos<len(tape), t)
        if not t%STEP:
            y,x = divmod(pos,160)
            require(saved[t]==(x-96,y-64,('north','east','south','west')[heading],packed), t)
    require(len(tape)-tape.count(0)==14431,'nonzero')
    print('Matched all',len(saved),'poses and boards. Nonzero at endpoint',14431)


def audit():
    check_axioms(HERE,['LossPilot'],[NS+'.'+name for name in
        'replay reached inside outside pose future entrance'.split()]+
        [NS+'.block'+str(t) for t in range(BLOCK,N+1,BLOCK)])
    compare()


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',action='store_true')
    p.add_argument('--replay',action='store_true')
    args = p.parse_args()
    run(HERE,'lake','build','LossPilot')
    if args.input:
        for name,src in generate().items():
            require((HERE/name).read_bytes()==src.encode(), name)
    audit()
    if args.replay:
        run(HERE,'lake','env','leanchecker','--verbose','LossPilot')
