"""Audit the optional Atlas study. Run from any directory with Python 3.10+."""
import argparse
import csv
from hashlib import sha256
from io import StringIO
from itertools import product
from pathlib import Path
import re
import runpy
import subprocess
import sys

from generate import HERE, HIST, MOD, openings, sources, survey

ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT/'scripts'))
from audit import check_axioms, run

# Original TurmiteLean bytes at 2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393.
HISTORY = {
    'LLLRLLLR': '4d7b23bfc7da68f9fccc5ad82b350b6f824cd35dcf0347fe2fd7727284348d02',
    'PackedReplay': 'b7dac22e289d59d5cb14e5993f51d6f635c4442cd26e5665798a94e9041a69cf',
    'Atlas': '14b4170bfb1d2191ce6e48a1e84c7d2879ca6aa9a18f8380a392c7719d08bfb0',
}
SURVEY = '01707a12d996f540f6257b07fd8e03b94c19ee7e4673d6bb711a2c211eca0082'
CONTROL = 'LLRLRRLRLRRRLR'


def check_sources():
    upstream = HERE.parent/'diagonal-highways/proofs/scripts/verify.py'
    runpy.run_path(str(upstream))['check_sources'](False)
    if sha256(survey.read_bytes()).hexdigest() != SURVEY:
        raise ValueError('Unexpected survey revision')
    for name, digest in HISTORY.items():
        original = (HIST/(name+'.lean')).read_text()
        if name == 'Atlas':
            original = original.replace('import Cohort.History.', 'import TurmiteLean.Highways.')
        if name == 'PackedReplay':
            original = original.split('\n-- Interop extension.')[0]
            original = re.sub(r'\b6\b','5',original)
            original = original.replace('Six bits','Five bits').replace('six bits','five bits')
        if sha256(original.encode()).hexdigest() != digest:
            raise ValueError('Unexpected upstream edits in '+name)
    for path, text in sources().items():
        if path.read_text() != text:
            raise ValueError(f'{path.name} differs from regenerated witnesses')
    for file in [*MOD.rglob('*.lean'),*HERE.glob('*.lean'),*(ROOT/'TurmiteInterop').glob('*.lean')]:
        if re.search(r'\b(sorryAx|sorry|admit|native_decide|ofReduceBool)\b|^\s*(?:private )?axiom\s|import\s+Challenge\b',
                     file.read_text(), re.M):
            raise ValueError('Check source '+str(file))
    print('Recovered three historical source hashes and regenerated both witness files.')


def by_word(data):
    reader = csv.DictReader(StringIO(data))
    table = {}
    for row in reader:
        w = row['rule']
        if w in table or not w or set(w)-set('LR'):
            raise ValueError('Duplicate or invalid word '+w)
        table[w] = row
    return table


def compare(export):
    # Determine membership independently from the survey, without the Lean list.
    source = by_word(survey.read_text())
    expanded = [a+''.join(t) for a in openings for n in range(17-len(a))
                for t in product('LR',repeat=n)]
    powers = {w for w in source if any(len(w)<len(a) and (w*16).startswith(a) for a in openings)}
    wanted = set(expanded) | powers
    if (len(expanded),len(powers),len(wanted)) != (3158,13,3171) or CONTROL in wanted:
        raise ValueError('Unexpected selection')
    for flags, keys in [([],wanted),(['--control'],{CONTROL})]:
        text = run(HERE, 'lake','env','lean','--run','Export.lean',*flags,
                   stdout=subprocess.PIPE).stdout
        got = by_word(text)
        if got.keys()!=keys:
            raise ValueError(f'Membership mismatch {got.keys() ^ keys}')
        for w,r in got.items():
            if r != source[w]:
                raise ValueError(f'Row mismatch for {w}: {r} vs {source[w]}')
        if not flags:
            cohort_text = text
    print('Matched all nine fields on 3,171 distinct rows and the separate rigid control.')
    if export:
        export.write_text(cohort_text)


def audit():
    namespaces = {
        'TurmiteInterop.Itinerary': 'driftKey_shift checkAt_sound',
        'TurmiteInterop.Itinerary.Plan': 'phase_hit phase_inj visit_count minimum_of_check',
        'AtlasCohort': 'fromEntry historyBlock Family.counts Family.transport powerPositions '
                       'Projection.geometry roster mem_suffixes mem_direct geometry primitive_iff '
                       'unique_words Row.first_spec Row.flex_iff Row.positional classified census '
                       'traceKeys_spec trace_totals control_check Control.geometry Control.rigid',
    }
    names = [ns+'.'+n for ns,targets in namespaces.items() for n in targets.split()]
    names.extend('AtlasCohort.f'+w for w in openings)
    check_axioms(HERE, ['Cohort'], names)
    print(f'Passed {len(names)} axiom checks.',flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--export',type=Path,help='write the checked subset to a new CSV')
    parser.add_argument('--fresh',action='store_true',help='also replay the complete kernel import closure')
    args = parser.parse_args()
    if args.export and args.export.exists():
        parser.error('Use a new output path')
    check_sources()
    run(HERE,'lake','build')
    guide = (ROOT/'docs/VisitCount.md').read_text()
    example = guide.split('```lean\n',1)[1].split('```',1)[0]
    run(HERE,'lake','env','lean','--stdin',input=example)
    compare(args.export)
    audit()
    if args.fresh:
        run(HERE,'lake','env','leanchecker','--fresh','--verbose','Cohort')
        print('Fresh replay passed.')
