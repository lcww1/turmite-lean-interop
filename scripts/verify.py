"""Verify the specification, proofs, example client and optional Git dependency."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from audit import ALLOWED, CONFIG, ROOT, TARGETS, check_axioms, run


def isolated_spec():
    spec = (ROOT / 'Challenge.lean').read_text()
    model = (ROOT / 'TurmiteInterop/Model.lean').read_text()
    marker = '@[expose] public section'
    if not spec[spec.index(marker):].startswith(model[model.index(marker):]):
        raise ValueError('Challenge and library model definitions differ')
    if len(spec.splitlines()) > 1000 or len(spec.encode()) > 100 * 1024:
        raise ValueError('Challenge exceeds the review limits')
    names = ['TurmiteInterop.' + name for name in re.findall(r'^theorem (\w+)', spec, re.M)]
    if names != TARGETS or spec.count('by sorry') != len(TARGETS) or not names:
        raise ValueError('Comparator targets do not match Challenge')
    if set(CONFIG['permitted_axioms']) != ALLOWED:
        raise ValueError('Unexpected comparator axiom list')
    meta = json.loads((ROOT / 'formalization.yaml').read_text())
    if [st['lean'] for st in meta['alignment']['statements']] != names:
        raise ValueError('Metadata and comparator targets differ')
    for file in [*ROOT.glob('*.lean'), *ROOT.glob('TurmiteInterop/*.lean'),
                 *ROOT.glob('examples/*.lean')]:
        source = file.read_text()
        if not source.startswith('module\n') or len(source.splitlines()) > 10000:
            raise ValueError('Check module header or length: ' + file.name)
        if file.name != 'Challenge.lean' and re.search(
                r'\b(sorry|sorryAx|admit|axiom|native_decide)\b|import\s+Challenge\b', source):
            raise ValueError('Check proof sources: ' + file.name)
    with tempfile.TemporaryDirectory() as tmp:
        for file in ('Challenge.lean', 'lean-toolchain'):
            shutil.copyfile(ROOT / file, Path(tmp) / file)
        print('Checking isolated statements. Expect one placeholder warning per target.', flush=True)
        run(tmp, 'lean', 'Challenge.lean')


def client(git, rev):
    with tempfile.TemporaryDirectory() as tmp:
        dst = Path(tmp)
        shutil.copyfile(ROOT / 'lean-toolchain', dst / 'lean-toolchain')
        shutil.copyfile(ROOT / 'examples/Client.lean', dst / 'Client.lean')
        src = ('git = ' + json.dumps(git) + '\nrev = ' + json.dumps(rev)
               if git else 'path = ' + json.dumps(str(ROOT)))
        (dst / 'lakefile.toml').write_text('''name = "Consumer"
defaultTargets = ["Client"]

[[lean_lib]]
name = "Client"

[[require]]
name = "TurmiteLeanInterop"
''' + src + '\n')
        readme = (ROOT / 'README.md').read_text()
        snippet = readme.split('```lean\n', 1)[1].split('```', 1)[0]
        (dst / 'Check.lean').write_text(snippet)
        run(dst, 'lake', 'update', 'TurmiteLeanInterop')
        run(dst, 'lake', 'build')
        run(dst, 'lake', 'env', 'leanchecker', '--verbose', 'Client')
        run(dst, 'lake', 'lean', 'Check.lean')
        if git:
            clone = dst / '.lake/packages/TurmiteLeanInterop'
            head = run(clone, 'git', 'rev-parse', 'HEAD', stdout=subprocess.PIPE).stdout.strip()
            print('Downstream dependency commit:', head)
            if re.fullmatch('[a-f0-9]{40}', rev) and rev != head:
                raise ValueError('Lake used an unexpected commit')


def proofs(fresh):
    run(ROOT, 'lake', 'build')
    extra = ['one_step', 'same_period', 'period_sets', 'decode_encode', 'encode_decode',
             'painted_decode', 'highway_decode_iff', 'valid_seed', 'painted_seed',
             'Tests.classic_run', 'Tests.circle_no_highway',
             'GuardedReplay.Guarded.transfer', 'GuardedReplay.Guarded.untouched',
             'GuardedReplay.of_frame', 'GuardedReplay.certify',
             'Itinerary.Corner.Closed.untouched', 'Itinerary.Corner.Closed.hit_iff',
             'Itinerary.Corner.visible_reached', 'Itinerary.Corner.Closed.history_iff',
             'Itinerary.Corner.extreme_iff', 'Itinerary.Corner.FirstChange.local_count',
             'Itinerary.Corner.FirstChange.exact', 'Itinerary.Corner.FirstChange.sharp',
             'Itinerary.Corner.FirstChange.column', 'Itinerary.Corner.Marks.history',
             'Itinerary.Corner.new_head', 'Itinerary.Corner.FirstChange.lost',
             'Itinerary.Corner.Extreme.loss_iff', 'Itinerary.Corner.Extreme.away_iff',
             'Itinerary.Corner.Extreme.here_iff', 'Itinerary.Corner.FirstChange.return_iff',
             'Itinerary.Corner.Extreme.parity', 'Itinerary.Corner.Extreme.unique_remote',
             'Itinerary.Corner.axis_clock', 'Itinerary.Corner.Extreme.replacement', 'Itinerary.Corner.Extreme.all_losses',
             'Itinerary.Corner.Extreme.uncovered', 'Itinerary.Corner.Extreme.only_order',
             'Itinerary.Corner.Extreme.unique_order', 'Itinerary.Corner.Extreme.only_entry',
             'Itinerary.Corner.Extreme.old_or_new', 'Itinerary.Corner.Extreme.unchanged',
             'Itinerary.Corner.Flank.corners', 'Itinerary.Corner.Flank.outside',
             'Itinerary.Corner.Flank.clear', 'Itinerary.Corner.Flank.losses',
             'Itinerary.Corner.Flank.visible', 'Itinerary.Corner.Flank.visible_losses',
             'Itinerary.Corner.Boundary.exact_iff', 'Itinerary.Corner.Boundary.between',
             'Itinerary.Corner.Boundary.add', 'Itinerary.Corner.Boundary.step',
             'Itinerary.Corner.Boundary.interval', 'Itinerary.Corner.Extreme.lifetime_iff',
             'Tests.CornerInterval.covered', 'Tests.CornerInterval.entry',
             'Tests.CornerInterval.replacement', 'Tests.CornerInterval.single',
             'Tests.CornerRow.advance', 'Tests.CornerRow.single', 'Tests.CornerRow.double', 'Tests.CornerRow.middle',
             'Itinerary.Residue.step_total', 'Itinerary.Residue.grouped', 'Itinerary.Residue.isolated',
             'Tests.VisitResidues.wrap', 'Tests.VisitResidues.pair',
             'Itinerary.Residue.mass', 'Itinerary.Residue.count_period_of_mass', 'Tests.ResidueProbe.vertical',
             'Tests.ResidueProbe.seeded', 'Tests.ResidueProbe.negative',
             'Itinerary.Residue.from_boards', 'Itinerary.Residue.least', 'Itinerary.Residue.count_period',
             'Tests.Interruptions.interrupted', 'Tests.Interruptions.overlap',
             'Tests.CornerRay.pair', 'Tests.CornerRay.gap',
             'Tests.DoubleLoss.early', 'Tests.DoubleLoss.sharp', 'Tests.DoubleLoss.consecutive',
             'Itinerary.Corner.Joint.count', 'Itinerary.Corner.Joint.distance_count', 'Itinerary.Corner.Joint.at_head',
             'Itinerary.Corner.Joint.next_read', 'Itinerary.Corner.Joint.follows',
             'Tests.DoubleLoss.both_counts', 'Itinerary.Corner.no_three',
             'Itinerary.Corner.DoubleStep.change', 'Itinerary.Corner.DoubleStep.counts',
             'Itinerary.Corner.Joint.departure', 'Itinerary.Corner.Joint.outer',
             'Itinerary.Corner.Joint.unit_side', 'Itinerary.Corner.Joint.gap',
             'Itinerary.Corner.Extreme.separated', 'Itinerary.Corner.Extreme.together_iff',
             'Itinerary.Corner.Extreme.third_iff', 'Itinerary.Corner.Joint.update',
             'Itinerary.Corner.two_losses', 'Itinerary.Corner.Extreme.between', 'Itinerary.SamePath.heading',
             'Itinerary.SamePath.rank_eq', 'Itinerary.SamePath.forces',
             'Itinerary.TurnPrefix.suffices_for', 'Itinerary.samePath_iff',
             'Onset.pose_of_position', 'Onset.turns_of_pose', 'Onset.preceding', 'Onset.extend_position',
             'Onset.exact_pose', 'Onset.zero_pose', 'Onset.separates_binary', 'Onset.observation_iff_pose',
             'Onset.exact_binary', 'Onset.pullback_field', 'Onset.pullback_pose', 'Onset.pullback_observation',
             'Onset.same_start', 'Onset.observation_any_lag', 'Onset.pose_any_lag', 'Onset.position_any_lag',
             'Onset.turns_any_lag', 'Onset.closed_total', 'Onset.winding_copies', 'Onset.factors',
             'Onset.least_of_winding', 'Onset.least_observed', 'Onset.entry_boundary', 'Onset.last_of_entry',
             'Onset.step_reverse', 'Onset.reverse_step', 'Onset.join', 'Onset.rewind_spec',
             'Onset.construct_entry', 'Onset.entry_heading', 'Onset.position_of_entry',
             'Onset.construct_opposite', 'Onset.construct_binary', 'Onset.construct_same_turn', 'Onset.cut',
             'Onset.realizable_iff', 'Onset.binary_boundary', 'Onset.binary_onsets', 'Onset.two_steps',
             'Onset.copyIndex_shift', 'Onset.lastIndices_iff', 'Onset.region_reset', 'Onset.checkReset_sound',
             'Tests.BusyAnt.shape', 'Tests.BusyAnt.primitive', 'Tests.BusyAnt.last_list',
             'Tests.BusyAnt.entry_list', 'Tests.BusyAnt.entries', 'Tests.BusyAnt.signed',
             'Tests.BusyAnt.controls', 'Tests.BusyAnt.valid', 'Tests.BusyAnt.support',
             'Tests.BusyAnt.trajectory', 'Tests.BusyAnt.itinerary', 'Tests.BusyAnt.reset',
             'Tests.BusyAnt.highway', 'Tests.BusyAnt.least', 'Tests.BusyAnt.classification',
             'Tests.BusyAnt.realise', 'Tests.BusyAnt.zero_entry', 'Tests.BusyAnt.revisited',
             'SingleSite.run_add', 'SingleSite.Same.initial', 'SingleSite.same_iff', 'SingleSite.possible_iff',
             'SingleSite.recover', 'SingleSite.possible_of_injective', 'SingleSite.last_of_merge',
             'SingleSite.predecessor_alphabet', 'SingleSite.stable_finite', 'SingleSite.rewind',
             'SingleSite.at_clock', 'SingleSite.alternative_iff', 'SingleSite.entry_iff',
             'SingleSite.entry_by_write', 'SingleSite.realizable_iff', 'SingleSite.injective_iff',
             'Steady.pack_run', 'Steady.pack_injective', 'Steady.injective_iff', 'Steady.onto_of_injective',
             'Steady.realizable_iff', 'Steady.last_of_entry', 'Steady.ant_injective',
             'Tests.SingleSite.irreversible', 'Tests.SingleSite.erased_entry',
             'Tests.SingleSite.swap_injective', 'Tests.SingleSite.same_read', 'Tests.SingleSite.infinite_head',
             'SingleSite.recover_covered',
             'SingleSite.covered_of_no_last',
             'SingleSite.prefix_recovery_in',
             'SingleSite.prefix_recovery',
             'Tests.BusyAnt.FirstReads.forced',
             'Tests.BusyAnt.FirstReads.table0',
             'Tests.BusyAnt.FirstReads.table1',
             'Tests.BusyAnt.FirstReads.immediate',
             'Tests.BusyAnt.FirstReads.one',
             'Tests.BusyAnt.SmallSeeds.ok',
             'Tests.BusyAnt.SmallSeeds.sizes',
             'Tests.BusyAnt.SmallSeeds.phases',
             'Tests.BusyAnt.SmallSeeds.immediate44',
             'Tests.BusyAnt.SmallSeeds.immediate77',
             'Tests.BusyAnt.SmallSeeds.data39',
             'Tests.BusyAnt.SmallSeeds.entry39',
             'Tests.BusyAnt.place_injective',
             'Tests.BusyAnt.observed_events',
             'Tests.BusyAnt.return_table',
             'Tests.BusyAnt.eligible_of_entry',
             'Tests.BusyAnt.actual_block',
             'Tests.BusyAnt.actual_one',
             'Tests.BusyAnt.lower_zero',
             'Tests.BusyAnt.lower_one',
             'Tests.BusyAnt.witness44',
             'Tests.BusyAnt.witness77',
             'Tests.BusyAnt.witness39',
             'Tests.BusyAnt.minimum_zero',
             'Tests.BusyAnt.minimum_one',
             'Tests.BusyAnt.optimal_zero',
             'Tests.BusyAnt.optimal_one']
    check_axioms(ROOT, ['Solution', 'Tests'], TARGETS + ['TurmiteInterop.' + s for s in extra])
    if fresh:
        run(ROOT, 'lake', 'env', 'leanchecker', '--verbose', '--fresh', 'Tests')
    else:
        for name in ('TurmiteInterop', 'Solution', 'Tests'):
            run(ROOT, 'lake', 'env', 'leanchecker', '--verbose', name)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true', help='replay the complete test import closure')
    parser.add_argument('--git', help='test the example using this Git URL instead of the local path')
    parser.add_argument('--rev', help='Git revision for the example')
    args = parser.parse_args()
    if bool(args.git) != bool(args.rev):
        parser.error('pass --git and --rev together')
    isolated_spec()
    proofs(args.fresh)
    client(args.git, args.rev)
    print('All checks passed.')
