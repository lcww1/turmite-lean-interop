"""Check the Atlas partition, provenance, rejection cases and optional real census."""
import ast
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import atlas_ledger as a

sys.path.insert(0, str(a.ATLAS))
import progress


class PartitionTests(unittest.TestCase):
    def test_reference_parity(self):
        tree = ast.parse((a.ATLAS/'progress.py').read_text())
        calls = [n for n in ast.walk(tree) if isinstance(n, ast.Call)]
        build, = [n for n in calls if getattr(n.func, 'id', '') == 'run'
                  and getattr(n.args[2], 'value', '') == 'build']
        direct = [ast.literal_eval(x) for x in build.args[3:]]
        self.assertEqual(direct.pop(), 'Short16.Emit')
        self.assertEqual(len(set(direct)), 42)
        assigned = [t for job in a.PARTS for t in a.targets(job)]
        self.assertCountEqual(assigned, direct)
        groups, = [n.iter for n in ast.walk(tree) if isinstance(n, ast.For)
                   and isinstance(n.iter, ast.List)]
        keys = [(script, *args) for _, _, script, args in ast.literal_eval(groups)]
        keys += [(n.args[0].value,) for n in calls if getattr(n.func, 'id', '') == 'lean_rows'
                 and isinstance(n.args[0], ast.Constant)]
        self.assertEqual(len(set(keys)), 83)
        self.assertCountEqual(keys, [cmd for job in a.PARTS for cmd in a.commands(job)])


    @unittest.skipUnless(os.environ.get('ATLAS_REFERENCE_OUTPUT'), 'requires complete release output')
    def test_covers_release(self):
        # Frozen comparison against be27a39. Run only for this release.
        dest = Path(os.environ['ATLAS_REFERENCE_OUTPUT'])
        self.assertEqual(a.sha((dest/'atlas-progress.csv').read_bytes()),
                         '92a50b1f6e1040c7a9fdf9bb92bf0e4c7837fdac8035dc9a7187a8424b8462ab')
        tracker = dest/'atlas-viewer'
        entries = sorted(p.relative_to(tracker).as_posix()+' '+a.sha(p.read_bytes())
                         for p in tracker.rglob('*') if p.is_file())
        self.assertEqual(len(entries), 127)
        self.assertEqual(a.sha('\n'.join(entries).encode()),
                         'a10ac7fe4bbda430579cc40379a303eb3aad8b9f9aed7a8042a404d39a666cbf')


class HandoffTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)
        self.dest = self.path/'bundles'
        self.dest.mkdir()
        self.file = self.dest/'census.json'
        self.needs = {'census': {'result':'success', 'outputs':{}}}
        head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=a.ROOT, text=True).strip()
        for context in (patch.dict(os.environ, GITHUB_REPOSITORY='test/atlas', GITHUB_SHA=head,
                                   GITHUB_RUN_ID='1', GITHUB_RUN_ATTEMPT='1', GITHUB_JOB='census',
                                   RUNNER_TEMP=tmp.name, ATLAS_CAPTURE='1'),
                        patch.dict(a.PARTS, {'census':('Cohort','Export Export--control')}, clear=True)):
            context.start()
            self.addCleanup(context.stop)

    def populate(self):
        for cmd in a.commands('census'):
            a.record(a.ATLAS, ('lake','env','lean','--run',*cmd), 'rule,p\nLLR,1\n')

    def fixture(self):
        self.populate()
        real = subprocess.run
        def gate(cmd, **kwargs):
            if cmd[0] == 'lake':
                self.assertEqual(cmd, ['lake','--rehash','--no-build','build','Cohort'])
                self.assertTrue(kwargs['check'])
                return subprocess.CompletedProcess(cmd, 0)
            return real(cmd, **kwargs)
        with patch.object(subprocess, 'run', gate):
            self.needs['census']['outputs']['ledger'] = a.seal('census', self.dest)

    def test_require_proofs(self):
        self.populate()
        with patch.object(subprocess, 'run', side_effect=subprocess.CalledProcessError(1, 'lake')):
            with self.assertRaises(subprocess.CalledProcessError):
                a.seal('census', self.dest)
        self.assertFalse(self.file.exists())

    def test_capture(self):
        args = ('lake','env','lean','--run','Export.lean')
        a.record(a.ATLAS, (*args,'--sample'), 'wrong')
        self.assertFalse(a.captured(('Export.lean',)).exists())
        self.populate()
        self.populate()
        with self.assertRaises(ValueError):
            a.record(a.ATLAS, args, 'changed')

    def test_missing_or_failed(self):
        self.fixture()
        self.assertEqual(set(a.receive(self.dest, self.needs)), set(a.commands('census')))
        with self.assertRaises(ValueError):
            a.receive(self.dest, {})
        for status in ('failure','cancelled','skipped'):
            self.needs['census']['result'] = status
            with self.assertRaises(ValueError):
                a.receive(self.dest, self.needs)
        self.needs['census']['result'] = 'success'
        self.file.unlink()
        with self.assertRaises(ValueError):
            a.receive(self.dest, self.needs)

    def test_stale_or_modified(self):
        self.fixture()
        original = self.file.read_bytes()
        self.file.write_bytes(original+b' ')
        with self.assertRaisesRegex(ValueError, 'digest'):
            a.receive(self.dest, self.needs)
        # Recompute the transport digest to exercise independent inner checks.
        mutations = [lambda d: d['records'].pop(),
                     lambda d: d['records'].append(d['records'][0]),
                     lambda d: d['records'].__setitem__(1, d['records'][0])]
        for section in ('identity','records'):
            first = json.loads(original)[section]
            for field in first if section == 'identity' else first[0]:
                def change(doc, section=section, field=field):
                    obj = doc[section] if section == 'identity' else doc[section][0]
                    obj[field] = 'different'
                mutations.append(change)
        for change in mutations:
            doc = json.loads(original)
            change(doc)
            raw = json.dumps(doc).encode()
            self.file.write_bytes(raw)
            self.needs['census']['outputs']['ledger'] = a.sha(raw)
            with self.assertRaises(ValueError):
                a.receive(self.dest, self.needs)

    @unittest.skipUnless(os.environ.get('TEST_ATLAS_COHORT') == '1', 'requires built Cohort')
    def test_real_cohort(self):
        import runpy
        runpy.run_path(str(a.ATLAS/'verify.py'))['compare'](None)
        self.needs['census']['outputs']['ledger'] = a.seal('census', self.dest)
        with patch.object(progress, 'run', side_effect=AssertionError('unexpected Lean invocation')):
            data = a.receive(self.dest, self.needs)
        self.assertEqual([len(progress.parse_export(data[key])) for key in a.commands('census')],
                         [3171, 1])


if __name__ == '__main__':
    unittest.main()
