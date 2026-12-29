"""Check both classifications and replay the complete primitive study."""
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
    'TurmiteInterop.Itinerary': 'follows_iff observed_iff classify plan_exists rotationTest_iff',
    'TurmiteInterop.Itinerary.Plan': 'clear_exists rank_shift fits_shift read_blocks multiples '
                                    'spectrum lag_iff fits_window uniform realize encode_bits '
                                    'all_multiples aperiodic least_rigid single_edit dichotomy '
                                    'rotation_iff injective_rigid flexible_iff',
}
files = [STUDY/'Primitive.lean', *(STUDY/'Primitive').glob('*.lean'),
         *(ROOT/'TurmiteInterop').glob('*.lean')]
for file in files:
    source = file.read_text()
    if not source.startswith('module\n') or re.search(
        r'\b(sorry|sorryAx|admit|axiom|native_decide)\b|import\s+Challenge\b', source):
        raise ValueError(f'Check source {file}')
names = [ns+'.'+name for ns, group in TARGETS.items() for name in group.split()]
run(STUDY, 'lake', 'build')
run(STUDY, 'lake', 'env', 'lean', '--run', 'survey/Check.lean')
check_axioms(STUDY, ['Primitive'], names)
run(STUDY, 'lake', 'env', 'leanchecker', '--fresh', '--verbose', 'Primitive')
print(f'Fresh replay passed. Verified {len(names)} axiom reports.')
