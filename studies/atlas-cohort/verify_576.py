"""Verify the 77 new frontier cases, 615 prefix proofs and mixed checkpoints."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re

from generate_576 import generated, selected, boundaries
from generate_frontier import departure_counts
from generate_reuse import BOX, BITS, START, STOP, STEP, WORD, checkpoints
from generate_sparse import snapshot, walk
from progress import lean_rows
from verify_420 import NAMES as FOURTH, THIRD, PRIOR, SHORT, sources as earlier_sources, cells
from verify_reuse import sources as reuse_sources
from verify_short import check_cases
from verify_frontier import HERE, CASES, FRONTIER, check_axioms, check_receipt, replay, run

NS = 'AtlasFrontier.Short.Through576'
RECEIPT = HERE/'frontier576-replay.csv'
PROOF = 'Frontier576.Verified'
NAMES = [r['rule'] for r in selected()]


def sources():
    earlier_sources()
    reuse_sources()
    previous = set(CASES) | set(SHORT) | set(PRIOR) | set(THIRD) | set(FOURTH)
    through = [r['rule'] for r in FRONTIER if int(r['period']) <= 576]
    if len(previous) != 558 or len(through) != 635 or len(set(NAMES)) != 77:
        raise ValueError('Unexpected cohort sizes')
    if [w for w in through if w not in previous] != NAMES or set(through) != previous | set(NAMES):
        raise ValueError('Selection differs from subtraction without outcome filtering')
    for path, digest in [
        (HERE/'frontier576-sources.csv', 'd83154a73bc9ecb995ee954116fcabbbe7e6f273de1956005897bc1993c923a2'),
        (RECEIPT, '1039e6460ef4aff271c5a5f3dc16563af455b9ed10fdc5e959cb004e9d1e3d9b'),
    ]:
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError('Changed manifest or receipt '+path.name)
    check_cases('frontier576-sources.csv', NAMES)
    for path, text in generated():
        if path.read_bytes() != text.encode():
            raise ValueError('Changed generated source '+str(path))
    files = [HERE/'Frontier576.lean', HERE/'Frontier576Export.lean', HERE/'Schedule576Export.lean',
             HERE/'Detail576Export.lean', *(HERE.parents[1]/'TurmiteInterop').glob('Checkpoint*.lean')]
    for f in [*files, *(HERE/'Frontier576').rglob('*.lean')]:
        if re.search(r'\b(sorry|sorryAx|admit|native_decide|ofReduceBool|axiom)\b|import\s+Challenge\b',
                     f.read_text()):
            raise ValueError('Check source '+str(f))
    print('Recovered 77 original Atlas cases. Regenerated every proposed witness and checkpoint.')


def audit():
    guide = (HERE.parents[1]/'docs/CheckpointReplay.md').read_text()
    snippet = guide.split('```lean\n', 1)[1].split('```', 1)[0]
    run(HERE, 'lake','env','lean','--stdin',input=snippet)
    targets = ('census minima distinct totals periods primitive classified flexible '
               'cutoffs finite_check finite_classification exact_rows fits prefixes resume '
               'Extended.proof exact_seeds exact_schedule paired exact_plans horizons batch_horizons '
               'scheduled_bounds resume_plan exact_prices optimal_all lowest totals_checked short_chains '
               'starts_pruned direct available least_payload partition disjoint unscheduled split_counts '
               'same_records line_counts both_checks Horizontal.counterexample Horizontal.actual Horizontal.four_counts')
    targets += (' same_plans Longer.actual_costs Longer.scores Longer.minimum'
                ' Longer.encoded Longer.checked Longer.replay Longer.start_pruned Longer.least_payload')
    names = [NS+'.'+name for name in targets.split()]
    names.extend('TurmiteInterop.CheckpointReplay.'+n for n in
                 ('certify chain_sound resume finish_append chain_append length_encode encode_eq '
                  'includes legal_of_mem optimal_sound supplied_eq length_prices minimum_supplied '
                  'run_of_check same_prices best_chain realize Choice.plans_best plan_best').split())
    names.extend('AtlasFrontier.Reuse.'+WORD+'.'+n for n in ('continuation','replay','endpoint','resume'))
    for w in NAMES:
        names.extend('TurmiteLean.Highways.Frontier.'+w+'.'+n
                     for n in ('continuation','prepared','blank_if_entry'))
        names.extend(['AtlasFrontier.'+w+'.evidence', NS+'.seed'+w, NS+'.ext'+w, NS+'.line'+w])
    check_axioms(HERE, [PROOF], names)
    print(f'Passed {len(names)} axiom checks.', flush=True)


def check_tiles():
    """Compare every relative checkpoint with an independently packed full snapshot."""
    if (BOX, BITS, START, STOP, STEP) != ((-24,-24,48,48), 4, 16384, 32768, 256):
        raise ValueError('The checked frame or segmentation changed')
    commands = ['import '+PROOF,
                'open TurmiteInterop TurmiteInterop.SparseReplay',
                'set_option Elab.async false', 'set_option maxRecDepth 65536',
                'set_option maxHeartbeats 32000000',
                f'example : {NS}.wide = (⟨-24,-24,48,48,4⟩ : Replay.Frame) := by rfl']
    def compare(expr, packed):
        commands.append(f'example : {expr} = {packed} := by decide +kernel')
    commands.append('def delta : Option CheckpointReplay.Checkpoint → Option PatchReplay.Patch '
                    '| some (.patch p) => some p | _ => none')
    profile = lean_rows('Detail576Export.lean')
    if [r['rule'] for r in profile] != NAMES:
        raise ValueError('Profile roster mismatch')
    checks = patches = benefits = 0
    for ref, desc in zip(selected(),profile):
        w = ref['rule']
        _, saved = walk(w, 2048, 1, STEP)
        start = f'(liftTile 1 1 1 {NS}.seed{w}.last)'
        previous = snapshot(BOX, BITS, *saved[256], True)
        compare(start, previous)
        old = cells(saved[256])
        counts = []
        weights, bits, _, _ = boundaries(w)
        for j,t in enumerate(range(512,2049,STEP), 1):
            packed = snapshot(BOX, BITS, *saved[t], True)
            compare(f'CheckpointReplay.finish {start} ({NS}.ext{w}.parts.take {j})', packed)
            if not bits[j-1]:
                compare(f'some (PatchReplay.diff {previous} {packed})',
                        f'delta ({NS}.ext{w}.parts[{j-1}]?)')
                patches += 1
            previous = packed
            new = cells(saved[t])
            changed = sum(old.get(k)!=new.get(k) for k in old.keys() | new.keys())
            counts.append((changed,len(new)))
            old = new
            checks += 1
        exported = list(zip(*(map(int,desc[k].split('|')) for k in ('changed_tiles','occupied_tiles')),
                            strict=True))
        if (counts != weights or counts != exported or
                desc['layout'] != ''.join('F' if b else 'P' for b in bits) or
                int(desc['patches']) != bits.count(False) or
                int(desc['supplied']) != sum(pair[b] for pair,b in zip(counts,bits))):
            raise ValueError('Incorrect tile costs or layout for '+w)
        benefits += sum(a<b for a,b in counts)
        p,dx,dy = (int(ref[k]) for k in ('period','dx','dy'))
        m, line = (min(departure_counts(w,p,dx,dy,whole_line=b).values()) for b in (False,True))
        accepts = any(all(w[(k+i)%len(w)] == w[i%len(w)] for i in range(line)) for k in range(1,len(w)))
        if (m != int(ref['min_visits']) or line != int(desc['line_minimum']) or
                str(accepts).lower() != desc['line_accepts']):
            raise ValueError('Wrong grouping or rotation test for '+w)
    if (checks,patches,benefits)!=(539,55,115):
        raise ValueError('Changed schedule')
    long_endpoints = []
    long_costs = []
    for t,state in checkpoints().items():
        if t >= START:
            ref = f'AtlasFrontier.Reuse.{WORD}.at{t}'
            compare(ref,snapshot(BOX,BITS,*state,True))
            new = cells(state)
            if t > START:
                long_endpoints.append(ref)
                changes = sum(old.get(k)!=new.get(k) for k in old.keys() | new.keys())
                long_costs.append(f'({changes},{len(new)})')
            old = new
    compare(f'{NS}.Longer.costs', '['+','.join(long_costs)+']')
    compare(f'{NS}.Longer.endpoints.map (CheckpointReplay.nextState AtlasFrontier.Reuse.{WORD}.at{START})',
            '['+','.join(long_endpoints)+']')
    run(HERE, 'lake','env','lean','--stdin',input='\n'.join(commands)+'\n')
    print('Matched 616 batch snapshots, 55 canonical patches, 65 long-walk states and both visit tests.')


def export():
    rows = lean_rows('Frontier576Export.lean')
    if [r['rule'] for r in rows] != NAMES:
        raise ValueError('Export roster mismatch')
    for row, ref in zip(rows, selected()):
        if any(row[k] != v for k,v in ref.items()):
            raise ValueError('Survey differs for '+ref['rule'])
    check_receipt(rows, RECEIPT)
    schedule = lean_rows('Schedule576Export.lean')
    if [r['rule'] for r in schedule] != SHORT + PRIOR + THIRD + FOURTH + NAMES:
        raise ValueError('Schedule roster mismatch')
    receipts = []
    for path in (HERE/'short-replay.csv', HERE/'frontier256-replay.csv',
                 HERE/'frontier320-replay.csv', HERE/'frontier420-replay.csv', RECEIPT):
        with path.open() as f:
            receipts.extend(csv.DictReader(f))
    if [(r['rule'],r['clock']) for r in receipts] != [(r['rule'],r['clock']) for r in schedule]:
        raise ValueError('Schedule clocks differ from receipts')
    expected = dict.fromkeys(SHORT+PRIOR, '256') | dict.fromkeys(THIRD, '512') | dict.fromkeys(FOURTH, '1024')
    expected.update(dict.fromkeys(NAMES, '2048'))
    expected[WORD] = '32768'
    if {r['rule']:r['steps'] for r in schedule} != expected:
        raise ValueError('Changed prefix length')
    print('Matched all nine fields on 77 rows and the 615 proved prefix lengths.')
    print('Visit minima', Counter(r['min_visits'] for r in rows))
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true', help='fresh kernel replay of the full proof closure')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay', action='store_true', help='rerun the two shortest numerical walks')
    group.add_argument('--all-replays', action='store_true', help='rerun all 137,842,873,482 moves')
    group.add_argument('--tapes', type=Path, help='directory with one saved RULE.tape per word')
    args = parser.parse_args()
    sources()
    run(HERE, 'lake','build', PROOF, 'Frontier.Export')
    audit()
    check_tiles()
    rows = export()
    if args.replay or args.all_replays or args.tapes:
        sample = [r['rule'] for r in sorted(rows,key=lambda r:int(r['clock']))[:2]]
        replay(rows, args.all_replays or bool(args.tapes), RECEIPT, sample, args.tapes)
    if args.fresh:
        run(HERE, 'lake','env','leanchecker','--fresh','--verbose', PROOF)
        print('Fresh replay passed.')
