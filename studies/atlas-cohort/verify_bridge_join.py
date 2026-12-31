"""Check the Mega100 joins in isolation, without rebuilding the 18 shared files.

The initial 92,274,688 moves and 613 guarded segments remain premises here.
Only the original Mega100 proof supplies the complete chain from blank.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from textwrap import indent
from time import monotonic

from verify_bridge_anchor import IMPORTS, anchor
from verify_bridge_blocks import EXITS, NAMESPACE, START, STOP, WORD, partition
from verify_sparse import HERE, check_axioms, run
from audit import ALLOWED

FOLDER = HERE / 'Mega100'
NS = 'AtlasFrontier.BridgeTrial'
GATES = ((-58,280), (-313,6))
STAGES = ('BridgeTrialFirst', 'BridgeTrialNorth', 'BridgeTrialWest')
SHARED = 'BridgeTrialData'
JOIN = 'BridgeTrialJoin'


def module(imports, body, names=()):
    prefix = ''.join(f'import {name}\n' for name in imports)
    text = prefix + f'''
namespace {NS}
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier.{WORD} (band clock)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 256000000
set_option Elab.async false

{body}

end {NS}
'''
    if re.search(r'\b(sorry|admit|axiom|native_decide|ofReduceBool|unsafe)\b', text):
        raise ValueError('Unsupported proof feature')
    return text + ''.join(f'#print axioms {NS}.{name}\n' for name in names)


def plan():
    rows = [row for group in partition() for row in group]
    groups = [[rows[0]]] + [[row for row in rows if t in row[:2]] for t in EXITS]
    if [len(group) for group in groups] != [1,2,2]:
        raise ValueError('Expected the initial block and two split blocks')
    for group in groups:
        if sum(b-a for a,b,_ in group) != 16384:
            raise ValueError('Wrong physical block length')
    return rows, groups


def section(path):
    text = path.read_text()
    return text.split(f'namespace {NAMESPACE}\n',1)[1].split(f'\nend {NAMESPACE}')[0]


def declarations():
    """Keep the three original append trees and both padding checks verbatim."""
    body = section(FOLDER / (WORD+'.lean'))
    expected = ('continuation0 prior0 first_exit0 transported0 lifted0 '
                'continuation1 prior1 first_exit1 transported1 lifted1 '
                'continuation2 replay endpoint resume').split()
    parts = [s for s in body.split('\n\n') if s.startswith('theorem ') or '\ntheorem ' in s]
    parsed = {}
    for part in parts:
        item = part[part.index('theorem '):].strip()
        parsed[item.split()[1]] = item
    if list(parsed) != expected:
        raise ValueError('Changed aggregate declarations')
    return parsed


def data(groups, term):
    """Collect only the definitions actually needed for these closed tests."""
    shared = (FOLDER / 'Shared.lean').read_text()
    old = f'abbrev at{START} := Mega88.{WORD}.at{START}'
    if shared.count(old) != 1 or shared.count('Mega88.') != 2:
        raise ValueError('Changed historical dependency')
    shared = shared.replace(old, f'def at{START} : Snapshot := {term}')
    defs = dict((key, line) for line, key in
                re.findall(r'^((?:def|abbrev) (\w+) .*)$', shared, re.M))
    chunks = ['\n'.join(section(FOLDER / f'Block{b}.lean') for _,b,_ in group)
              for group in groups]
    used = {'pad0','pad1','grid','grid0','grid1',f'at{STOP}'}
    used.update(set(re.findall(r'\b\w+\b', '\n'.join(chunks))) & defs.keys())
    pending = list(used)
    while pending:
        for key in re.findall(r'\b\w+\b', defs[pending.pop()]):
            if key in defs and key not in used:
                pending.append(key)
                used.add(key)
    inputs = {s for s in used if re.fullmatch(r'(at|after)\d+',s)}
    needed = {f'at{STOP}'}
    for group in groups:
        for a,b,_ in group:
            needed.update((('after' if a in EXITS else 'at')+str(a), f'at{b}'))
    if inputs != needed:
        raise ValueError('Unexpected concrete endpoints')
    body = '\n'.join(value for key,value in defs.items() if key in used)
    return module([*IMPORTS,'BridgeAnchors'], body), chunks, inputs


def trial(group, chunk, i, decls):
    """Check an entire block, including its change of frame when present."""
    names = [f'block{b}' for _,b,_ in group]
    tests = '\n'.join(f'example : {ty} := block{b}' for _,b,ty in group)
    if i:
        (a,t,_),(_,b,_) = group
        j = i-1
        x,y = GATES[j]
        checks = f'''
{decls[f'transported{j}']}

theorem crossing{j} : BridgeAnchors.Crossing Mega88.window88 pad{j} (ant band)
    at{a} at{b} {t-a} {b-t} ({x},{y}) :=
  BridgeAnchors.cross (p := pad{j}) block{t} transported{j} block{b}
    (by decide +kernel) (by decide +kernel)
'''
        names.extend((f'transported{j}', f'crossing{j}'))
        chunk += checks
    return module([SHARED], chunk+'\n'+tests, names), names


def premises(rows, concrete):
    """Give shared, unknown boundaries the same term at both incident edges."""
    references = {}

    def at(match):
        name = match[0]
        return name if name in concrete else f'(proposed {match[1]})'

    def tree(items, expr):
        if len(items) == 1:
            _,b,ty = items[0]
            references[f'block{b}'] = expr
            return re.sub(r'\bat(\d+)\b',at,ty)
        mid = len(items)//2
        left = tree(items[:mid],expr+'.1')
        right = tree(items[mid:],expr+'.2')
        return f'({left} ∧\n  {right})'

    return tree(rows,'missing'), references


def aggregate(rows, groups, concrete, decls):
    """Typecheck the original aggregate under explicit, typed open obligations."""
    closed = {b for group in groups for _,b,_ in group}
    pending = [row for row in rows if row[1] not in closed]
    if len(pending) != 613:
        raise ValueError('Wrong number of open segment obligations')
    required, refs = premises(pending, concrete)
    # Guard against dropping, repeating or permuting a proof in the original tree.
    uses = [int(b) for line in decls.values() for b in re.findall(r'\bblock(\d+)\b', line)]
    if uses != [b for _,b,_ in rows]:
        raise ValueError('Aggregate differs from the ordered physical intervals')
    original = f'Mega88.{WORD}.replay'
    if sum(line.count(original) for line in decls.values()) != 1:
        raise ValueError('Unexpected earlier bridge')
    body = []
    for name, statement in decls.items():
        if name.startswith('transported'):
            continue  # imported from the independent exit proofs
        proof = re.sub(r'\bblock\d+\b', lambda m:refs.get(m[0],m[0]), statement)
        proof = proof.replace(original,'history').replace('theorem ','have ',1)
        body.append(indent(proof, '  '))
    text = f'''
def Pending (proposed : Nat → Snapshot) : Prop :=
  {required}

theorem joined (proposed : Nat → Snapshot)
    (history : Segment grid0 (ant band) initial at{START} {START})
    (missing : Pending proposed) :
    Segment grid (ant band) initial at{STOP} {STOP} ∧
    walk (ant band) blank {STOP} = decode grid at{STOP} ∧
    walk (ant band) blank clock = walk (ant band) (decode grid at{STOP}) 8203 ∧
    ((∀ t, t < {EXITS[0]} → grid0.Inside (pos (ant band) blank t)) ∧
      pos (ant band) blank {EXITS[0]} = (-58,280) ∧
      ¬ grid0.Inside (pos (ant band) blank {EXITS[0]})) ∧
    ((∀ t, t < {EXITS[1]} → grid1.Inside (pos (ant band) blank t)) ∧
      pos (ant band) blank {EXITS[1]} = (-313,6) ∧
      ¬ grid1.Inside (pos (ant band) blank {EXITS[1]})) := by
''' + '\n'.join(body) + '''
  exact ⟨replay,endpoint,resume,first_exit0,first_exit1⟩'''
    return module(STAGES, text, ['joined'])


def sources(rows, groups, term):
    decls = declarations()
    shared, chunks, inputs = data(groups, term)
    yield SHARED, shared, []
    for i, group in enumerate(groups):
        text, names = trial(group, chunks[i], i, decls)
        yield STAGES[i], text, names
    yield JOIN, aggregate(rows, groups, inputs, decls), ['joined']


def original(text):
    """Match each concrete snapshot to its counterpart in the full shared history."""
    names = re.findall(r'^(?:def|abbrev) ((?:at|after)\d+) : Snapshot :=',text,re.M)
    if len(names) != 11 or names[0] != f'at{START}' or names[-1] != f'at{STOP}':
        raise ValueError('Changed inventory of saved checks')
    header = '''import Mega100.Shared
import BridgeTrialData
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
open AtlasFrontier
'''
    return header + ''.join(
        f'example : BridgeTrial.{key} = Mega100.{WORD}.{key} := '+
        ('by decide +kernel' if key == f'at{START}' else 'rfl')+'\n'
        for key in names)


def verify(work, name, text, names, search):
    path = work / (name+'.lean')
    path.write_text(text)
    start = monotonic()
    cmd = ['lake','env','env','LEAN_PATH='+search]
    report = run(HERE,*cmd,'lean','-R',str(work),str(path),'-o',str(path.with_suffix('.olean')),
                 stdout=subprocess.PIPE).stdout
    print(report, end='')
    for n in names:
        full = NS+'.'+n
        match = re.search(r"^'"+re.escape(full)+r"' (?:does not depend on any axioms|"
                          r"depends on axioms: \[([^\]]*)\])$", report, re.M)
        if not match or set((match[1] or '').replace(',',' ').split()) - ALLOWED:
            raise ValueError('Missing or unexpected axiom report for '+full)
    built = monotonic()
    checked = run(HERE,*cmd,'leanchecker','--verbose',name,
                  stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout
    if re.findall(r'^replaying (\S+)', checked, re.M) != [name]:
        raise ValueError('Wrong replay module for '+name)
    print(f'{name} build={built-start:.2f}s replay={monotonic()-built:.2f}s',flush=True)


def audit(args):
    rows, groups = plan()
    for group in groups:
        print('Block',group[0][0],'to',group[-1][1],'pieces',[b-a for a,b,_ in group])
    with TemporaryDirectory() as temp:
        work = Path(temp)
        if not args.plan:
            run(HERE,'lake','build',*IMPORTS,'BridgeAnchors')
            check_axioms(HERE,['BridgeAnchors'],['AtlasFrontier.BridgeAnchors.cross'])
            run(HERE,'lake','env','leanchecker','--verbose','BridgeAnchors')
            search = run(HERE,'lake','env','printenv','LEAN_PATH',stdout=subprocess.PIPE).stdout
        term = anchor(work)
        for name, text, names in sources(rows,groups,term):
            print(name, len(text.encode()), sha256(text.encode()).hexdigest(),flush=True)
            if not args.plan:
                verify(work,name,text,names,temp+os.pathsep+search.strip())
        if args.historical:
            run(HERE,'lake','build','Mega100.Shared')
            run(HERE,'lake','env','env','LEAN_PATH='+temp+os.pathsep+search.strip(),
                'lean','--stdin',input=original((work/(SHARED+'.lean')).read_text()))
            print('Checked all 11 concrete snapshots against the original shared definitions.')
    if not args.plan:
        print('Checked 49,152 guarded moves, both frame changes and conditional composition.')
        print('The earlier segment from blank and 613 other guarded segments remain inputs.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--plan',action='store_true',help='generate sources only')
    options.add_argument('--historical',action='store_true',help='also compare all 11 snapshots to the historical build')
    audit(parser.parse_args())
