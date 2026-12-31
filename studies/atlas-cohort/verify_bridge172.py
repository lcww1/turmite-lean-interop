"""Reproduce the period-172 suffix and check its conditional conclusions.

The two numerical replays can detect transcription errors. They do not
supply Lean with a proof of the 100,384,768-move prefix.
"""
import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from generate_bridge172 import FRAME, OUTPUT, STEP, WORD, generated
from generate_sparse import snapshot
from verify_sparse import HERE, check_axioms, run


def checks():
    if WORD != 'LLRRRLLLLLLRRLRL' or FRAME != (-316,-313,623,627) or STEP != 1024:
        raise ValueError('Rule or frame mismatch')
    with (HERE/'short-replay.csv').open() as stream:
        entry, = [r for r in csv.DictReader(stream) if r['rule']==WORD]
    if int(entry['clock']) != 100393112:
        raise ValueError('Survey clock mismatch')
    body = OUTPUT.read_text()
    if generated() != body:
        raise ValueError('Terminal snapshots have changed')
    tiles = dict(re.findall(r'^def (tile\d+) : Nat := (0x[0-9a-f]+)$', body, re.M))
    states = dict(re.findall(r'^def at(\d+) : Snapshot := (.+)$', body, re.M))
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'walk')
        run(HERE,'c++','-std=c++17','-O3','replay_frontier.cpp','-o',exe)
        for t in (100384768,100393112,100393285,100393984):
            out = subprocess.check_output([exe],input=f'{WORD} {t}\n'.encode())
            pose,_,tape = out.partition(b'\n')
            x,y,h,w,e,s,n = map(int,pose.split())
            width = e-w+1
            if len(tape)!=width*(n-s+1) or (w,s,width,n-s+1)!=FRAME:
                raise ValueError(f'Wrong frame at {t}')
            if t == 100393112:
                if ([x,y,h,w,e,s,n]!=[int(entry[k]) for k in 'x y heading west east south north'.split()]
                        or sha256(tape).hexdigest()!=entry['rectangle_sha256']):
                    raise ValueError('Independent entrance differs from survey')
            elif t == 100393285:
                if (x,y,h)!=(247,-252,1):
                    raise ValueError('Wrong endpoint after the early departures')
                for a in range(251,e+1):
                    for b in range(s,-255):
                        if tape[a-w+width*(b-s)] != int((a,b)==(251,-256)):
                            raise ValueError(f'Unexpected mark at {(a,b)}')
            else:
                saved = re.sub(r'tile\d+', lambda m: tiles[m[0]], states[str(t)])
                board = {(w+i%width,s+i//width):v for i,v in enumerate(tape) if v}
                if snapshot(FRAME,4,(x,y,h),board,True)!=saved:
                    raise ValueError(f'Wrong snapshot at {t}')
    print('Reproduced the proposals, survey rectangle and southeast marks.', flush=True)


def verify():
    modules = ['Bridge172.'+part for part in ('Data','Endpoint','Separation','Blocks','Suffix','Field')]
    modules.append('Bridge172')
    run(HERE,'lake','build','Bridge172')
    names = ['AtlasFrontier.'+name for name in
             ('Handoff.entry_of_decoded','Handoff.hit_of_endpoint','Handoff.reach',
              'Handoff.classify_seed','first_clear_of_corner')]
    names += ['AtlasFrontier.Bridge172.part'+str(t) for t in range(100385792,100393985,1024)]
    names += ['AtlasFrontier.Bridge172.'+n for n in (
        'firstEight suffix queries cutoff match_all neighbors valid_seed seeded atCut entered classified '
        'southeast stable mixed checked blank_field exception repeat_cell inside '
        'path_from_hit block_eq moved_eq twice later_block clear_iff sharp').split()]
    tests = '''
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary AtlasFrontier
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band)
open AtlasFrontier.Bridge172
set_option autoImplicit false
attribute [local irreducible] walk
example : Classified band (decode grid at100384768) 8344 172 1 true := seeded
example : walk (ant band) blank 100384768 = decode grid at100384768 →
    Classified band blank 100393112 172 1 true := classified
example : walk (ant band) blank 100384768 = decode grid at100384768 →
    ∃ h : Plan (ant band) blank, h.N = 100393112 ∧ h.p = 172 ∧ h.v = (2,-2) ∧
      (∀ K, h.Clear K ↔ 100393710 ≤ K) ∧
      ∀ K, 100393710 ≤ K → h.MinimumVisits K 1 := sharp
'''
    check_axioms(HERE,['Bridge172'],names,tests)
    run(HERE,'lake','env','leanchecker','--verbose',*modules)
    print(f'Checked {len(names)} declarations and replayed {len(modules)} modules. '
          'The blank prefix remains open.')


if __name__=='__main__':
    checks()
    verify()
