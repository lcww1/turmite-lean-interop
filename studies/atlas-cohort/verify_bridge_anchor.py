"""Verify the first guarded Mega100 block without importing the history of its tiles.

By default this tests a conditional segment in a temporary Lean module.
--historical additionally checks the proposed starting state against the
original Mega88.Shared. That extra check needs the large historical build.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from generate_sparse import snapshot
from verify_sparse import HERE, run
from audit import ALLOWED


WORD = 'LLRRRRLRRLRLRLRR'
START = 92_274_688
STOP = 92_291_072
FRAME = (-312,-280,592,560)
MODULE = 'BridgeFirst'
NS = 'AtlasFrontier.'+MODULE
BASE = 'AtlasFrontier.Mega100.'+WORD
IMPORTS = ['Continue.Bridge','Mega88.Guard','Frontier.Classification','Frontier.Atlas.'+WORD]


def anchor(directory):
    exe = str(directory/'walk')
    run(HERE,'c++','-std=c++17','-O3','replay_frontier.cpp','-o',exe)
    data = subprocess.check_output([exe], input=f'{WORD} {START}\n'.encode())
    header,_,board = data.partition(b'\n')
    x,y,h,w,e,s,n = map(int,header.split())
    if (x,y,h)!=(-12,-26,0) or len(board)!=(e-w+1)*(n-s+1):
        raise ValueError('Unexpected checkpoint pose or incomplete board')
    tape = {(w+i%(e-w+1),s+i//(e-w+1)):v for i,v in enumerate(board) if v}
    return snapshot(FRAME,4,(x,y,h),tape,True)


def pilot(term):
    folder = HERE/'Mega100'
    block = (folder/f'Block{STOP}.lean').read_text()
    typ = f'Mega88.Guarded Mega88.window88 grid0 (ant band) at{START} at{STOP} 16384'
    if f'theorem block{STOP} : {typ} :=' not in block:
        raise ValueError('Changed segment type')
    start = f'abbrev at{START} := Mega88.{WORD}.at{START}'
    shared = (folder/'Shared.lean').read_text()
    if shared.count(start)!=1 or shared.count('Mega88.')!=2:
        raise ValueError('Changed dependency on the historical state')
    # Retain the original shared definitions used by this single block,
    # in source order. A missing definition is also an elaboration error.
    defs = dict(re.findall(r'^(?:def|abbrev) (\w+) (.*)$',shared,re.M))
    needed = set(re.findall(r'\b\w+\b',block)) & defs.keys()
    pending = list(needed)
    while pending:
        for name in re.findall(r'\b\w+\b',defs[pending.pop()]):
            if name in defs and name not in needed:
                pending.append(name)
                needed.add(name)
    if ('at'+str(START)) not in needed or ('at'+str(STOP)) not in needed:
        raise ValueError('Lost a boundary')
    body = []
    for line in shared.splitlines():
        match = re.match(r'^(?:def|abbrev) (\w+) ',line)
        if match and match[1] in needed:
            body.append(f'def at{START} : Snapshot := {term}' if line == start else line)
    lines = [f'import {name}' for name in IMPORTS]
    lines += [f'namespace {NS}', 'open TurmiteInterop TurmiteInterop.SparseReplay',
              f'open TurmiteLean.Highways.Frontier.{WORD} (band)',
              'set_option autoImplicit false','set_option maxRecDepth 65536',
              'set_option maxHeartbeats 32000000','set_option Elab.async false']
    lines.extend(body)
    section = block.split(f'namespace {BASE}\n',1)[1].split(f'\nend {BASE}')[0]
    lines.extend([section,f'example : {typ} := block{STOP}',f'#print axioms block{STOP}',f'end {NS}'])
    return '\n'.join(lines)+'\n'


def historical(term):
    return f'''import Mega88.Shared
open TurmiteInterop.SparseReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
example : ({term} : Snapshot) = AtlasFrontier.Mega88.{WORD}.at{START} := by decide +kernel
'''


def main(compare):
    with TemporaryDirectory() as temp:
        work = Path(temp)
        term = anchor(work)
        text = pilot(term)
        print(f'Checked input plan, {len(text.encode()):,} bytes of temporary Lean source.', flush=True)
        run(HERE,'lake','build',*IMPORTS)
        source = work/f'{MODULE}.lean'
        source.write_text(text)
        begin = monotonic()
        report = run(HERE,'lake','env','lean','-R',temp,str(source),'-o',str(work/f'{MODULE}.olean'),
                     stdout=subprocess.PIPE).stdout
        print(report, end='')
        match = re.search(r"^'(?:AtlasFrontier\.BridgeFirst\.)?block92291072' depends on axioms: \[([^\]]*)\]$",
                          report, re.M)
        if not match or set(match[1].replace(',',' ').split()) - ALLOWED:
            raise ValueError('Unexpected axiom report')
        built = monotonic()
        path = run(HERE,'lake','env','printenv','LEAN_PATH',stdout=subprocess.PIPE).stdout.strip()
        run(HERE,'lake','env','env','LEAN_PATH='+temp+os.pathsep+path,
            'leanchecker','--verbose',MODULE)
        end = monotonic()
        print(f'Conditional first block, elaboration {built-begin:.2f}s, replay {end-built:.2f}s.')
        if compare:
            run(HERE,'lake','build','Mega88.Shared')
            run(HERE,'lake','env','lean','--stdin',input=historical(term))
            print('Full proposed snapshot equals the archived Mega88 checkpoint.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--historical',action='store_true')
    main(parser.parse_args().historical)
