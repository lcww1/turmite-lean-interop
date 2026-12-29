"""Selective builds and incremental invalidation for shared Lean tiles.

Use --run to measure Lake targets, or --input results.csv to audit a run.
See INCREMENTAL.md and verify_incremental.py for protocol and proof checks.
"""
import argparse
from collections import Counter
import csv
from datetime import datetime, timezone
from hashlib import sha256
from math import isfinite
import os
from pathlib import Path
import platform
import re
import shutil
from statistics import median
import subprocess
import sys
import tempfile
import time

from benchmark_modules import (BLOCK, DESIGN, END, ENV, HERE, PARTS, START, STEP, WORD,
                               checkpoints, measure, modules, paired, place, run, toolchain)

META = ('round order rule method start end spacing block edit target changed '
        'source_sha256 source_bytes').split()
FIELDS = META + ENV + ('utc_start load1_start built rebuilt_bytes olean_bytes '
                       'wall_s load1_end rss_bytes').split()
HEX = r'0x[0-9a-f]+'
DECL = re.compile(r'^def ([us][0-9]+) : Nat := ('+HEX+r')$',re.M)


def pairwise(local):
    """Move only common literals of consecutive pairs into pair-specific imports."""
    texts = local.copy()
    for i in (0,2):
        names = (f'Part{i}',f'Part{i+1}')
        pool = f'Tiles{i}{i+1}'
        common = sorted(set.intersection(*(set(re.findall(HEX,texts[n])) for n in names))-{'0x0'})
        labels = {v:f's{k}' for k,v in enumerate(common)}
        ns = 'Control.'+pool
        texts[pool] = '\n'.join(['import Basis','namespace '+ns,
            *(f'def {k} : Nat := {v}' for v,k in labels.items()),'end '+ns,''])
        for n in names:
            private = {k:v for k,v in DECL.findall(texts[n]) if v in labels}
            source = DECL.sub(lambda m:'' if m[2] in labels else m[0],texts[n])
            source = re.sub(r'\bu\d+\b',lambda m:private.get(m[0],m[0]),source)
            source = re.sub(HEX,lambda m:labels.get(m[0],m[0]),source)
            texts[n] = source.replace('import Basis',f'import {pool}\nopen {ns}').replace('\n\n','\n')
    return texts


def experiments():
    states = checkpoints()
    counts = [Counter(v for t in place(i) for v in re.findall(HEX,states[t])) for i in PARTS]
    # Match the same tile in all four layouts. Each owner uses it at least twice.
    def choose(n):
        return next(v for v in counts[0] if v!='0x0' and
                    all(c[v]>1 if i<n else c[v]==0 for i,c in enumerate(counts)))
    edits = {'private':choose(1),'two':choose(2)}
    layouts = {m:modules(states,m) for m in 'ABC'}
    layouts['D'] = pairwise(layouts['A'])
    if layouts['A']!=layouts['B']:
        raise ValueError('Controls differ')
    for trial,order in enumerate(DESIGN,1):
        for pos,m in enumerate(order,1):
            texts = layouts[m]
            variants = [('cold',texts,tuple(sorted(texts)))]
            for edit,v in edits.items():
                revised = {}
                for name,s in texts.items():
                    revised[name] = DECL.sub(lambda match:match[0]+(' + 0' if match[2]==v else ''),s)
                changed = tuple(sorted(n for n in texts if texts[n]!=revised[n]))
                expected = ('Part0',) if edit=='private' else {
                    'A':('Part0','Part1'),'B':('Part0','Part1'),
                    'C':('Basis',),'D':('Tiles01',)}[m]
                if changed!=expected or sum(s.count(' + 0\n') for s in revised.values())!=len(changed):
                    raise ValueError('Unexpected edit')
                variants.append((edit,revised,changed))
            if trial in (2,4):
                variants[1:] = reversed(variants[1:])
            yield (trial,pos,WORD,m,START,END,STEP,BLOCK),variants


def write_project(folder,texts):
    path = HERE.parents[1].as_posix()
    (folder/'lakefile.toml').write_text(
        f'name = "Rebuild"\n\n[[require]]\nname = "TurmiteLeanInterop"\npath = "{path}"\n\n'+
        ''.join(f'[[lean_lib]]\nname = "{n}"\n\n' for n in texts))
    (folder/'lean-toolchain').write_bytes((HERE/'lean-toolchain').read_bytes())
    for n,s in texts.items():
        (folder/(n+'.lean')).write_bytes(s.encode())


def key(names):
    return '|'.join(sorted(names)) or '-'


def fingerprint(texts):
    return sha256(''.join(n+'\0'+texts[n] for n in sorted(texts)).encode()).hexdigest()


def stages(variants):
    for edit,texts,changed in variants:
        for target in ('Part3','Joined'):
            yield (edit,target,key(changed),fingerprint(texts),
                   sum(len(s.encode()) for s in texts.values())),texts
        if edit=='cold':
            yield ('cached','Joined','-',fingerprint(texts),
                   sum(len(s.encode()) for s in texts.values())),texts


def build(folder,texts,target):
    out = folder/'.lake/build/lib/lean'
    def stats():
        return {n:(p.stat().st_mtime_ns,p.stat().st_size) for n in texts
                if (p:=out/(n+'.olean')).is_file()}
    before = stats()
    load = os.getloadavg()[0]
    stamp = datetime.now(timezone.utc).isoformat(timespec='milliseconds')
    start = time.perf_counter()
    log = run(folder,'lake','build',target,stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout
    elapsed = time.perf_counter()-start
    after = stats()
    built = {n for n in after if before.get(n)!=after[n]}
    reported = set(re.findall(r'\bBuilt (\w+) ',log))
    if reported!=built or 'Build completed successfully' not in log or target not in after:
        raise ValueError(f'Unexpected build output {built} {log}')
    return stamp,f'{load:.3f}',key(built),sum(after[n][1] for n in built),sum(
        v[1] for v in after.values()),f'{elapsed:.6f}',f'{os.getloadavg()[0]:.3f}'


def trial_run(folder,variants):
    """Each edited target starts from a copy of the same completely built project."""
    project = folder/'project'
    cache = folder/'baseline'
    project.mkdir()
    write_project(project,variants[0][1])
    for spec,texts in stages(variants):
        edit,target,changed,_,_ = spec
        if edit not in ('cached','cold'):
            shutil.rmtree(project)
            shutil.copytree(cache,project)
            for n in changed.split('|'):
                (project/(n+'.lean')).write_bytes(texts[n].encode())
        values = build(project,texts,target)
        if edit=='cached':
            shutil.copytree(project,cache)
        yield spec,values


PROBES = {'single':('Part3',),'pair':('Part2','Part3'),
          'split':('Part0','Part3'),'full':('Joined',)}


def requests(job,texts):
    """Generate fresh import files, their closure and a balanced order."""
    targets = dict(zip('ABCD',PROBES.values(),strict=True))
    for rep in range(1,4):
        for probe in DESIGN[(job[0]+rep-2)%4]:
            names = targets[probe]
            source = ''.join(f'import {name}\n' for name in names)
            closure = set(names)
            todo = list(names)
            while todo:
                for n in re.findall(r'^import (\S+)',texts[todo.pop()],re.M):
                    if n not in texts:
                        if n!='TurmiteInterop.MovingReplay':
                            raise ValueError('Unexpected external dependency')
                    elif n not in closure:
                        closure.add(n)
                        todo.append(n)
            spec = (f'import{rep}',key(names),'-',fingerprint(texts|{'probe':source}),
                    sum(len(texts[n].encode()) for n in closure))
            yield spec,closure,source,names[-1]


def probe_run(folder,job,texts,root,search):
    """Measure a fresh Lean process for each probe, after one untimed compilation."""
    write_project(folder,texts)
    build(folder,texts,'Joined')
    lib = folder/'.lake/build/lib/lean'
    env = dict(os.environ,LEAN_PATH=str(lib)+os.pathsep+search,LEAN_SYSROOT=str(root))
    for spec,closure,source,name in requests(job,texts):
        (lib/('Read'+name+'.lean')).write_bytes(source.encode())
        size = sum((lib/(n+'.olean')).stat().st_size for n in closure)
        stamp = datetime.now(timezone.utc).isoformat(timespec='milliseconds')
        load = os.getloadavg()[0]
        _,wall,rss = measure(lib,env,root/'bin','import',name)
        yield spec,(stamp,f'{load:.3f}','-',0,size,wall,f'{os.getloadavg()[0]:.3f}',rss)


def benchmark(phases=('build','import')):
    if sys.platform not in ('darwin','linux'):
        raise ValueError('Peak RSS measurement requires macOS or Linux')
    root,search = toolchain()
    version = run(HERE,root/'bin/lean','--version',stdout=subprocess.PIPE).stdout.strip()
    if not version.startswith('Lean (version 4.37.1,'):
        raise ValueError('Use pinned Lean')
    host = (platform.platform(),os.cpu_count(),version,platform.python_version(),2)
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(FIELDS)
    jobs = list(experiments())
    for phase in phases:
        for i,(job,variants) in enumerate([jobs[0],*jobs]):
            print('Timing' if i else 'Warm-up',phase,*job[:4],file=sys.stderr,flush=True)
            with tempfile.TemporaryDirectory(prefix='incremental-') as tmp:
                if phase=='import':
                    entries = probe_run(Path(tmp),job,variants[0][1],root,search)
                else:
                    entries = ((s,(*v,'-')) for s,v in trial_run(Path(tmp),variants))
                for spec,values in entries:
                    if i:
                        writer.writerow((*job,*spec,*host,*values))
                        sys.stdout.flush()


def expected_built(method,edit,target):
    """Dependency closure of the edited modules intersected with the requested target."""
    part = target=='Part3'
    basis = {'Basis','Part3'}
    if method=='D':
        basis.add('Tiles23')
    rest = {'Part0','Part1','Part2','Joined'}
    if method=='D':
        rest.add('Tiles01')
    if edit=='cold':
        return basis if part else rest
    if edit=='cached':
        return set()
    if edit=='private':
        return set() if part else {'Part0','Joined'}
    if edit!='two':
        raise ValueError('Unknown edit')
    if method=='C':
        return basis if part else basis|rest
    return set() if part else {'Part0','Part1','Joined'}|({'Tiles01'} if method=='D' else set())


def summarize(processes):
    data = {(r['edit'],r['target']):r for r in processes}
    stats = {}
    for field in ('source_bytes','olean_bytes'):
        stats[field] = data['cold','Joined'][field]
    stats['part_olean_bytes'] = data['cold','Part3']['olean_bytes']
    stats['cached_s'] = data['cached','Joined']['wall_s']
    stats['cold_s'] = data['cold','Part3']['wall_s']+data['cold','Joined']['wall_s']
    for edit in ('private','two'):
        for target,label in [('Part3',edit+'_import'),('Joined',edit)]:
            row = data[edit,target]
            stats[label+'_s'] = row['wall_s']
            stats[label+'_modules'] = 0 if row['built']=='-' else len(row['built'].split('|'))
            stats[label+'_bytes'] = row['rebuilt_bytes']
    stats['loads'] = [r[k] for r in processes for k in ('load1_start','load1_end')]
    return stats


def validate(path):
    """Regenerate all sources and check observed Lake invalidations and byte totals."""
    with path.open(newline='') as stream:
        reader = csv.DictReader(stream,strict=True)
        if reader.fieldnames!=FIELDS:
            raise ValueError('Unexpected fields')
        rows = list(reader)
    if len(rows)!=304:
        raise ValueError('Expected 112 measured Lake commands and 192 Lean imports')
    return validate_rows(rows)


def validate_rows(rows):
    """Enforce order, edited files, metadata, chronology and rebuild sets."""
    values,sizes,host,prior,elapsed = {},{},None,None,None
    records = iter(rows)
    jobs = list(experiments())

    def read(job,spec):
        nonlocal host,prior,elapsed
        row = next(records,{}).copy()
        if not row or None in row or not all(row.values()) or (
                tuple(row[k] for k in META)!=tuple(map(str,(*job,*spec)))):
            raise ValueError('Changed job, schedule or source fingerprint')
        machine = tuple(row[k] for k in ENV)
        if (host and host!=machine or int(row['cpu_count'])<1 or row['lean_threads']!='2'
                or not row['lean_version'].startswith('Lean (version 4.37.1,')):
            raise ValueError('Inconsistent toolchain or host')
        start = datetime.fromisoformat(row['utc_start'])
        if start.tzinfo!=timezone.utc or (prior and (
                start<=prior or (start-prior).total_seconds()+0.001<elapsed)):
            raise ValueError('Inconsistent time order')
        for field in ('source_bytes','rebuilt_bytes','olean_bytes','wall_s','load1_start','load1_end'):
            n = int(row[field]) if field.endswith('_bytes') else float(row[field])
            if not isfinite(n) or n<0 or (not n and field in ('source_bytes','olean_bytes','wall_s')):
                raise ValueError('Invalid measurement '+field)
            row[field] = n
        host,prior,elapsed = machine,start,row['wall_s']
        return row

    for job,variants in jobs:
        group = []
        for spec,_ in stages(variants):
            row = read(job,spec)
            if row['rss_bytes']!='-':
                raise ValueError('Lake rows have no RSS sample')
            method,edit,target = job[3],*spec[:2]
            built = expected_built(method,edit,target)
            if row['built']!=key(built) or bool(built)!=bool(row['rebuilt_bytes']):
                raise ValueError('Unexpected invalidation for '+str((method,edit,target)))
            sizes_key = ('A' if method=='B' else method,edit,target)
            pair = (row['rebuilt_bytes'],row['olean_bytes'])
            if sizes.setdefault(sizes_key,pair)!=pair or pair[0]>pair[1]:
                raise ValueError('Inconsistent compiled sizes')
            group.append(row)
        first,rest,cached,*edited = group
        full = rest['olean_bytes']
        if (first['rebuilt_bytes']!=first['olean_bytes'] or
                first['rebuilt_bytes']+rest['rebuilt_bytes']!=full or
                cached['olean_bytes']!=full or
                any(r['built']=='-' and r['olean_bytes']!=full for r in edited) or
                any(r['method']=='C' and r['edit']=='two' and r['target']=='Joined'
                    and r['rebuilt_bytes']!=r['olean_bytes'] for r in edited)):
            raise ValueError('Compiler output totals disagree')
        values[job[0],job[3]] = summarize(group)
    for job,variants in jobs:
        entry = values[job[0],job[3]]
        readings = {k:[] for k in PROBES}
        for spec,_,_,_ in requests(job,variants[0][1]):
            row = read(job,spec)
            if row['built']!='-' or row['rebuilt_bytes'] or int(row['rss_bytes'])<=0:
                raise ValueError('Bad import probe metadata')
            target = next(name for name,modules in PROBES.items() if key(modules)==spec[1])
            size = row['olean_bytes']
            size_key = ('A' if job[3]=='B' else job[3],'import',target)
            if sizes.setdefault(size_key,size)!=size:
                raise ValueError('Changed size of imported modules')
            row['rss_bytes'] = int(row['rss_bytes'])
            readings[target].append(row)
            entry['loads'].extend([row['load1_start'],row['load1_end']])
        for name,records_for_name in readings.items():
            if len(records_for_name)!=3:
                raise ValueError('Incomplete import measurement')
            for field in ('wall_s','rss_bytes','olean_bytes','source_bytes'):
                entry[name+'_'+field] = median(r[field] for r in records_for_name)
        if (entry['full_olean_bytes']!=entry['olean_bytes']
                or entry['single_olean_bytes']!=entry['part_olean_bytes']
                or entry['full_source_bytes']!=entry['source_bytes']
                or any(not entry['single_olean_bytes'] < entry[n+'_olean_bytes'] <
                       entry['olean_bytes'] for n in ('pair','split'))):
            raise ValueError('Build and import sizes disagree')
    if next(records,None) is not None:
        raise ValueError('Extra records')
    return values


def report(values):
    loads = [n for r in values.values() for n in r['loads']]
    print('One-minute load (min, median, max)',min(loads),median(loads),max(loads))
    print('metric method median median_change_pct min_change_pct max_change_pct lower_of_four')
    metrics = ['source_bytes','olean_bytes','part_olean_bytes','cold_s','cached_s',
               'private_import_s','private_s','two_import_s','two_s','two_bytes']
    metrics.extend(n+'_'+field for n in PROBES for field in ('olean_bytes','wall_s','rss_bytes'))
    for field in metrics:
        samples,ratios,gaps = paired(values,field)
        if field.endswith('_s'):
            print('Control gap %',field,*(round(100*f(gaps),2) for f in (min,median,max)))
        for name,vs,rs in zip(('AB','C','D'),zip(*samples),zip(*ratios),strict=True):
            print(field,name,round(median(vs),8),*(round(100*(f(rs)-1),2)
                  for f in (median,min,max)),sum(r<1 for r in rs))
    for field in ('private_modules','private_import_modules','two_modules','two_import_modules'):
        print(field,'A/B C D',*(values[1,m][field] for m in 'ACD'))


if __name__=='__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--input',type=Path,default=HERE/'incremental-benchmark.csv')
    group.add_argument('--run',action='store_true')
    args = cli.parse_args()
    if args.run:
        benchmark()
    else:
        report(validate(args.input))
