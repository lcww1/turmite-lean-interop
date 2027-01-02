"""Collect exact verified Atlas exports and join same-run receipts without invoking Lean."""
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ATLAS = ROOT / 'studies/atlas-cohort'
SURVEY = ROOT / 'studies/primitive-highways/survey/results.csv'

# One owner per proof root and per command, including its exact flags.
# Order here is independent of the order in which progress.py joins the rows.
PARTS = {
    'prefix1662': (
        'Cohort Frontier.Export Frontier.Windows Eleven Frontier576.Payload',
        'Export FrontierExport ShortExport Frontier256Export Frontier320Export '
        'Frontier420Export Frontier576Export Frontier726Export Frontier876Export '
        'Frontier1124Export Frontier1296Export Frontier1662Export ElevenExport Export--control '
        'ShortExport--complete Detail576Export Detail726Export Hits726Export Detail876Export '
        'Hits876Export Trace876Export Detail1124Export Hits1124Export Trace1124Export '
        'Detail1296Export Detail1662Export',
    ),
    'prefix3048': (
        'Thirteen Pair259 Twelve',
        'Frontier2060Export Frontier3048Export TwelveExport Pair259Export ThirteenExport '
        'Detail2060Export Detail3048Export',
    ),
    'prefix3884': (
        'SingleRight',
        'Frontier3884Export SingleRightExport Detail3884Export',
    ),
    'prefix6668': (
        '',
        'Frontier6668Export Detail6668Export',
    ),
    'prefix12396': (
        '',
        'Frontier12396Export FinalRExport Detail12396Export',
    ),
    'prefix24504': (
        'LastFailure',
        'Frontier24504Export LastFailureExport Detail24504Export',
    ),
    'prefix35252': (
        'Short38 LRPowers Short62 Short62.Emit',
        'Frontier35252Export Short38Export LRPowersExport Short62Export Detail35252Export',
    ),
    'short350': (
        'Sample264 Short350',
        'Gap328Export Short350Export',
    ),
    'gain-finish': (
        'GainFinish',
        'GainFinishExport',
    ),
    'short4000': (
        'Sample437',
        'Short4000Export NextLengthExport',
    ),
    'short3500': (
        '',
        'Short3500Export ByLengthExport',
    ),
    'short3000': (
        '',
        'Short3000Export GroupedExport',
    ),
    'short2500': (
        'Short2500 Short2500Wide',
        'Short2500Export Short2500WideExport',
    ),
    'five': (
        'Ten.Entry',
        'TenEntryExport',
    ),
    'short2000': (
        'Short2000',
        'Short2000Export',
    ),
    'switch56': (
        'SwitchJoin',
        'SwitchJoinExport',
    ),
    'short1600': (
        'Short1600',
        'Short1600Export',
    ),
    'short1300': (
        'Short1300',
        'Short1300Export',
    ),
    'short-million': (
        'ShortMillion',
        'ShortMillionExport',
    ),
    'short700': (
        'Short700',
        'Short700Export',
    ),
    'short508': (
        'Short508',
        'Short508Export',
    ),
    'short19': (
        'Short19 Short19.Rigid',
        'Short19Export Rigid19Export',
    ),
    'opposite': (
        'Short18 Short18.Rigid',
        'Short18Export Rigid18Export',
    ),
    'short16-base': (
        'Short16 Short16.Rigid Short30 Short30.Rigid Short25.Rigid',
        'Short16Export Rigid16Export Short30Export Rigid30Export Short25Export Rigid25Export '
        'Return60Export',
    ),
    'geometry': (
        'Sample154 WrapCases Short26 Short26.Rigid',
        'Short26Export RigidShortExport WrapCasesExport',
    ),
    'schedule72': (
        'ScheduleSeventyTwo',
        'ScheduleSeventyTwoExport',
    ),
}


def targets(job):
    return PARTS[job][0].split()


def commands(job):
    for token in PARTS[job][1].split():
        name, sep, arg = token.partition('--')
        yield (name + '.lean',) + ((sep + arg,) if sep else ())


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def identity():
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    if head != os.environ['GITHUB_SHA']:
        raise ValueError('Checkout differs from workflow commit')
    return dict(schema=1, commit=head,
                repository=os.environ['GITHUB_REPOSITORY'], run=os.environ['GITHUB_RUN_ID'],
                attempt=os.environ['GITHUB_RUN_ATTEMPT'],
                toolchain=(ROOT/'lean-toolchain').read_text().strip(),
                survey=sha(SURVEY.read_bytes()))


def captured(command):
    return Path(os.environ['RUNNER_TEMP'])/'atlas-capture'/('_'.join(command) + '.csv')


def record(cwd, args, stdout):
    """Only successful, full invocations assigned to this job can contribute."""
    job = os.environ['GITHUB_JOB']
    if (job not in PARTS or Path(cwd).resolve() != ATLAS or
            tuple(args[:4]) != ('lake', 'env', 'lean', '--run')):
        return
    command = tuple(args[4:])
    if command not in commands(job):
        return
    path = captured(command)
    path.parent.mkdir(exist_ok=True)
    raw = stdout.encode()
    try:
        with path.open('xb') as out:
            out.write(raw)
    except FileExistsError:
        # Some audits independently inspect the same export.
        if path.read_bytes() != raw:
            raise ValueError(f'Inconsistent repeated export {command}')


def count_rows(text):
    limit = csv.field_size_limit()
    try:
        csv.field_size_limit(max(limit, len(text)))
        reader = csv.reader(io.StringIO(text), strict=True)
        header = next(reader, [])
        if not header or len(set(header)) != len(header):
            raise ValueError('Invalid CSV header')
        count = 0
        for row in reader:
            if len(row) != len(header):
                raise ValueError('Invalid CSV width')
            count += 1
        if not count:
            raise ValueError('Empty Atlas export')
        return count
    finally:
        csv.field_size_limit(limit)


def entry(command, text):
    return dict(command=list(command), source=sha((ATLAS/command[0]).read_bytes()),
                csv=text, rows=count_rows(text), digest=sha(text.encode()))


def seal(job, dest):
    """Run only after the original audits pass. Never compile to repair a missing proof."""
    if job != os.environ['GITHUB_JOB']:
        raise ValueError('Wrong producer')
    if targets(job):
        subprocess.run(['lake', '--rehash', '--no-build', 'build', *targets(job)],
                       cwd=ATLAS, check=True)
    records = [entry(cmd, captured(cmd).read_bytes().decode()) for cmd in commands(job)]
    data = dict(identity=dict(identity(), producer=job, targets=targets(job)), records=records)
    raw = json.dumps(data, separators=(',', ':')).encode()
    with (dest/(job+'.json')).open('xb') as out:
        out.write(raw)
    return sha(raw)


def receive(directory, needs):
    """Validate all job results and independently supplied digests before using any row."""
    if set(needs) != set(PARTS) or {p.name for p in directory.iterdir()} != {
            job+'.json' for job in PARTS}:
        raise ValueError('Incomplete or unexpected Atlas producers')
    provenance = identity()
    data = {}
    for job, result in needs.items():
        if result['result'] != 'success':
            raise ValueError(f'Unsuccessful producer {job}')
        path = directory/(job+'.json')
        if path.is_symlink() or not path.is_file():
            raise ValueError('Expected a regular data file')
        raw = path.read_bytes()
        if sha(raw) != result['outputs']['ledger']:
            raise ValueError(f'Wrong digest for {job}')
        doc = json.loads(raw)
        if set(doc) != {'identity', 'records'} or doc['identity'] != dict(
                provenance, producer=job, targets=targets(job)):
            raise ValueError(f'Wrong provenance for {job}')
        for cmd, record in zip(commands(job), doc['records'], strict=True):
            if cmd in data or record != entry(cmd, record['csv']):
                raise ValueError(f'Invalid or duplicate export {cmd}')
            data[cmd] = record['csv']
    return data


if __name__ == '__main__':
    producer = os.environ['GITHUB_JOB']
    # These verifiers prove the target but do not run the ledger's specific exporter.
    if producer in {'five', 'switch56', 'gain-finish'}:
        command, = commands(producer)
        args = ('lake', 'env', 'lean', '--run', *command)
        result = subprocess.run(args, cwd=ATLAS, check=True, text=True, stdout=subprocess.PIPE)
        record(ATLAS, args, result.stdout)
    digest = seal(producer, Path(os.environ['RUNNER_TEMP']))
    with open(os.environ['GITHUB_OUTPUT'], 'a') as output:
        print(f'ledger={digest}', file=output)
    print(f'{producer} verified {len(targets(producer))} proof targets and '
          f'{len(list(commands(producer)))} exports. SHA-256 {digest}')
