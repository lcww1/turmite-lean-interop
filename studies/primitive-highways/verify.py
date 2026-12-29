"""Check both classifications and replay the complete primitive study."""
from collections import Counter
import csv
from pathlib import Path
import re
import sys

STUDY = Path(__file__).resolve().parent
ROOT = STUDY.parents[1]
sys.path.insert(0, str(ROOT/'scripts'))
from audit import check_axioms, run

TARGETS = {
    'Primitive.LLR': 'primitive path_cut positions visits unique classify fresh digit_read cut_iff '
                     'spectrum position_class legal follows mark_spectrum single_mark every_multiple '
                     'squares counterexample blank_cut multiple_cut minimum flexible via_general',
    'Primitive.Binary': 'rigid',
    'TurmiteInterop': 'prefix_escape',
    'TurmiteInterop.Itinerary': 'follows_iff observed_iff classify plan_exists rotationTest_iff',
    'TurmiteInterop.Itinerary.Plan': 'clear_bound clear_exists rank_shift fits_shift read_blocks multiples '
                                    'spectrum lag_iff fits_window uniform realize encode_bits '
                                    'all_multiples aperiodic least_rigid single_edit dichotomy '
                                    'rotation_iff injective_rigid flexible_iff',
}


def check_table():
    """Check the survey's counting units, independently of Lean's per-row test."""
    with (STUDY/'survey/results.csv').open(newline='') as source:
        rows = list(csv.DictReader(source))
    by_rule = {r['rule']: r for r in rows}
    keys = {r['trace'] for r in rows}
    if len(by_rule) != len(rows) or len(keys) != 1808 or not keys <= by_rule.keys():
        raise ValueError('Unexpected rules or trace keys')
    if sum(int(by_rule[k]['period']) for k in keys) != 39342758:
        raise ValueError('Unexpected total number of recorded departures')
    for r in rows:
        ref = by_rule[r['trace']]
        if any(r[f] != ref[f] for f in ('trace', 'period', 'dx', 'dy', 'min_visits')):
            raise ValueError(f"Inconsistent geometry for {r['rule']}")

    def counts(group, flexible, rigid):
        got = Counter(r['outcome'] for r in group)
        if got != Counter(flexible=flexible, rigid=rigid):
            raise ValueError(f'Expected {flexible} flexible and {rigid} rigid, got {got}')

    primitive = [r for r in rows if r['primitive'] == '1']
    counts(rows, 4847, 33)
    counts(primitive, 4810, 33)
    counts((r for r in primitive if r['rule'] == r['trace']), 1755, 33)
    counts((r for r in primitive if r['rule'] != r['trace']), 3055, 0)
    counts((r for r in rows if r['primitive'] == '0'), 37, 0)
    unique = {r['trace']: r for r in primitive}
    if any(unique[r['trace']]['outcome'] != r['outcome'] for r in primitive):
        raise ValueError('Primitive spellings on one trace key disagree')
    counts(unique.values(), 1760, 33)


files = [STUDY/'Primitive.lean', *(STUDY/'Primitive').glob('*.lean'),
         *(ROOT/'TurmiteInterop').glob('*.lean')]
for file in files:
    source = file.read_text()
    if not source.startswith('module\n') or re.search(
        r'\b(sorry|sorryAx|admit|axiom|native_decide)\b|import\s+Challenge\b', source):
        raise ValueError(f'Check source {file}')
names = [ns+'.'+name for ns, group in TARGETS.items() for name in group.split()]
check_table()
run(STUDY, 'lake', 'build')
guide = (ROOT/'docs/Classification.md').read_text()
client = guide.split('```lean\n', 1)[1].split('```', 1)[0]
run(STUDY, 'lake', 'env', 'lean', '--stdin', input=client)
run(STUDY, 'lake', 'env', 'lean', '--run', 'survey/Check.lean')
check_axioms(STUDY, ['Primitive'], names)
run(STUDY, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'Primitive')
print(f'Fresh replay passed. Verified {len(names)} axiom reports.')
