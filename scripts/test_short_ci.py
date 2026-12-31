"""Bounded regression tests. CSV fixtures are not evidence of a Lean build."""
import csv
import io
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

import short_ci as ci

sys.path.insert(0, str(ci.ATLAS))
import verify_sample311 as reader


def rows(name):
    with (ci.ATLAS / f'{name}-verified.csv').open() as f:
        return list(csv.DictReader(f))


def render(records):
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=records[0])
    writer.writeheader()
    writer.writerows(records)
    return buf.getvalue()


def sample311():
    return [row for name in [*(f'short{n}' for n in (62,38,26,25,30,16,18,19,350,508,700)),
                             'wrap-cases', 'return60', 'gap328'] for row in rows(name)]


class Coverage(unittest.TestCase):
    def test_pilot_and_rows(self):
        # Match the actual batch imports against the ordered roster, including non-pilots.
        for part, prior, pilot, total in [
                ('Short19', 'Short18', 10, 19), ('Short350', 'Short19', 13, 26),
                ('Short508', 'Sample264', 15, 25), ('Short700', 'Short508', 13, 22),
                ('ShortMillion', 'Short700', 9, 20)]:
            folder = ci.ATLAS / part
            csv_name = 'short-million' if part == 'ShortMillion' else part.lower()
            roster = [r['rule'] for r in rows(csv_name)]
            self.assertEqual((len(roster), len(set(roster))), (total, total))
            self.assertIn('import ' + prior, folder.with_suffix('.lean').read_text().splitlines())
            self.assertIn(part + '.Rows', ci.targets(part))
            self.assertNotIn(part, ci.targets(part))
            self.assertIn('import ' + part + '.Pilot', (folder/'Rows.lean').read_text().splitlines())
            for root, expected in [('Pilot', roster[:pilot]), ('Rows', roster[pilot:])]:
                source = (folder / (root + '.lean')).read_text()
                batches = re.findall(r'^import ' + part + r'\.(Batch\d+)$', source, re.M)
                # Imports can be permuted. Only the expression determines list order.
                expr = re.search(r'^def (?:first\d+|later) := (.+)$', source, re.M)[1]
                blocks = re.findall(r'block(\d+)', expr)
                self.assertCountEqual(batches, ['Batch' + n for n in blocks])
                rules = []
                for n in blocks:
                    contents = (folder / f'Batch{n}.lean').read_text()
                    values = re.findall(r'\b([LR]+)\.result\b', contents.split('def block' + n)[1])
                    imports = re.findall(r'^import ' + part + r'\.([LR]+)$', contents, re.M)
                    self.assertCountEqual(imports, values)
                    rules.extend(values)
                self.assertEqual(rules, expected, (part, root))

    def test_reader(self):
        records = sample311()
        data = render(records)
        reader.compare(data, data + '</script>')
        for field in ('position', 'pose', 'clock', 'rectangle', 'period', 'min_visits'):
            changed = records.copy()
            changed[306] = dict(changed[306], **{field: '0'})
            with self.subTest(field=field), self.assertRaises(ValueError):
                reader.compare(data, render(changed) + '</script>')
        for bad in (records[::-1], records[:-1], records + records[:1]):
            with self.assertRaises(ValueError):
                reader.compare(data, render(bad) + '</script>')
        duplicate = render(records[:-1] + records[:1])
        with self.assertRaises(ValueError):
            reader.compare(duplicate, duplicate + '</script>')

    def test_transfer(self):
        key = dict(attempt='1', event='push', sha='first')
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / 'incoming'
            src.mkdir()
            output = Path(tmp) / 'build'
            for part in ci.EARLY:
                build = Path(tmp) / part
                (build / 'ir').mkdir(parents=True)
                for name in ci.targets(part):
                    path = build / 'lib/lean' / name.replace('.', '/')
                    path.parent.mkdir(parents=True, exist_ok=True)
                    (build / 'ir' / (name + '.c')).write_text('sample')
                    for ext in ('.trace', '.olean'):
                        path.with_suffix(ext).write_text(name)
                with patch.object(ci, 'BUILD', build):
                    ci.stage(part, src / ('paths-1-early-' + part), key)

            with patch.object(ci, 'BUILD', output):
                with self.assertRaises(ValueError):
                    ci.restore('all', src, key)
                with self.assertRaises(ValueError):
                    ci.restore('early', src, dict(key, sha='second'))
                target = src / 'paths-1-early-Short19/lib/lean/Short19/Rows.olean'
                target.write_text('corrupt')
                with self.assertRaises(ValueError):
                    ci.restore('early', src, key)
                self.assertFalse(output.exists())
                target.write_text('Short19.Rows')
                ci.restore('early', src, key)
                self.assertEqual((output / 'lib/lean/Short19/Rows.olean').read_text(), 'Short19.Rows')


if __name__ == '__main__':
    unittest.main()
