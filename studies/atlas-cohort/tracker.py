"""Create the offline ledger, the new 31 records and the previous frequency exports."""
from collections import Counter, defaultdict
import csv
import json
from statistics import median
from pathlib import Path

HERE = Path(__file__).resolve().parent
CASES = ('https://github.com/lcww1/turmite-highway-atlas/blob/'
         '538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases/')


def index(name, key, size):
    with (HERE/name).open() as stream:
        records = list(csv.DictReader(stream))
    table = {r[key]:r for r in records}
    if len(records) != size or len(table) != size:
        raise ValueError('Invalid roster in '+name)
    return table


def old_profile(r):
    used = total = 0
    for a, b, mode in zip(r['changed_tiles'].split('|'), r['occupied_tiles'].split('|'),
                          r['layout'], strict=True):
        total += int(b)
        used += {'P':int(a), 'F':int(b)}[mode]
    if (len(r['layout']) != 7 or used != int(r['supplied']) or
            r['layout'].count('P') != int(r['patches'])):
        raise ValueError('Changed schedule for '+r['rule'])
    return dict(full_values=total, saved_values=total-used)


def write_csv(path, records):
    with path.open('x', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=list(records[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(records)


def check_reuse(rows, details, hits, lag, stop, size):
    """Reconcile a block-level export with its per-rule summary and prefix lengths."""
    roster = {r['rule'] for r in rows if r['study']==f'Frontier through {lag}'}
    prefixes = {r['rule']:int(r['checked_prefix']) for r in rows if r['checked_prefix']}
    local = {r['rule']:r.copy() for r in details}
    if len(details) != size or len(roster) != size or set(local) != roster:
        raise ValueError(f'Inconsistent roster through {lag}')
    by_word = defaultdict(list)
    targets = set()
    for h in hits:
        w = h['rule']
        a, b, dx, dy, sites = (int(h[k]) for k in ('earlier','later','dx','dy','sites'))
        if (w not in roster or not 256 <= a < b <= stop-16 or a%16 or b%16 or not (dx or dy)
                or not 1 <= sites <= 16 or (w,b) in targets):
            raise ValueError('Invalid translated interval for '+w)
        targets.add((w,b))
        by_word[w].append(h)
    for w, entry in local.items():
        blocks = by_word[w]
        origin = entry['seed_origin']
        if ((origin and (prefixes.get(origin, 0) < 256 or origin == w)) or
                prefixes.get(w) != (8192 if lag == 726 and w in
                    {'LLLLLLLRRLLLLRLL','LLLLLLRLLLLLRLLL'} else stop) or len(blocks) != int(entry['translated_blocks']) or
                sum(int(h['sites']) for h in blocks) != int(entry['footprint_entries'])):
            raise ValueError('Inconsistent reuse evidence for '+w)
        entry['reused_moves'] = 16*len(blocks) + (256 if origin else 0)
        if lag in (876, 1124):
            differences = [int(h['different']) for h in blocks]
            if (any(d < 0 or d > 16 for d in differences) or
                    sum(d > 0 for d in differences) != int(entry['turn_only']) or
                    len({int(h['earlier']) for h in blocks}) != int(entry['source_blocks']) or
                    len({int(h['later'])//256 for h in blocks}) != int(entry['active_intervals'])):
                raise ValueError('Inconsistent turn and read comparison for '+w)
            entry.update(different_reads=sum(differences), all_different_blocks=differences.count(16))
    return local, by_word


def observations(hits, traces, stop=8192):
    """Match every displayed pose and phase to a separate blank replay."""
    from generate_726 import trace
    result = defaultdict(dict)
    cache = {}
    for hit,row in zip(hits,traces,strict=True):
        w = hit['rule']
        if any(row[k]!=hit[k] for k in ('rule','earlier','later')):
            raise ValueError('Trace out of order')
        if w not in cache:
            cache[w] = trace(w,stop+1)
        path = cache[w]
        u,t = (int(hit[k]) for k in ('earlier','later'))
        dx,dy = int(hit['dx']),int(hit['dy'])
        source,target = path[u:u+17],path[t:t+17]
        different = 0
        for key,block in [('source',source),('target',target)]:
            if [tuple(map(int,z.split(':'))) for z in row[key].split('|')]!=block:
                raise ValueError('Trace differs from the blank trajectory '+w)
        for i,(a,b) in enumerate(zip(source,target,strict=True)):
            if (a[0]+dx,a[1]+dy,a[2])!=b[:3] or (i<16 and w[a[3]]!=w[b[3]]):
                raise ValueError('Incompatible pose or turn '+w)
            different += i<16 and a[3]!=b[3]
        if different!=int(hit['different']) or len({p[:2] for p in source[:-1]})!=int(hit['sites']):
            raise ValueError('Incorrect number of observations '+w)
        result[w][t] = [source,target]
    return result


def frequency_profile(roster, hits):
    """Reconstruct the aligned search across all 35 and check its selected targets."""
    from generate_726 import matches, trace
    profile, selected = {}, {}
    for w in sorted(roster):
        path = trace(w, 16384)
        pairs = [(u,t) for u,t,v,_ in matches(path,256,16,w) if v != (0,0)]
        count = Counter(u for u,_ in pairs)
        profile[w] = Counter(count.values())
        selected[w] = [(u,t) for u,t in pairs if count[u]>=16]
    if (sum(sum(v.values()) for v in profile.values()) != 1847 or
            sum(n*k for v in profile.values() for k,n in v.items()) != 3307 or
            max(k for v in profile.values() for k in v) != 40):
        raise ValueError('Changed frequency distribution')
    for w,expected in selected.items():
        if expected != [(int(r['earlier']),int(r['later'])) for r in hits.get(w,())]:
            raise ValueError('Changed selection of frequent sources for '+w)
    return profile


def timing_rows():
    """Derive the seven displayed comparisons from the two fixed timing datasets."""
    output = []
    for name, stop, count in [('frequent',8192,72), ('long',16384,18)]:
        with (HERE/(name+'-benchmark.csv')).open() as stream:
            records = list(csv.DictReader(stream))
        if len(records)!=count:
            raise ValueError('Incomplete timing table')
        long = name=='long'
        controls, reuse = (('A','B'),'R') if long else (('direct',),'restricted')
        indices = {(int(r['period']),int(r['round']),r['method']):r for r in records}
        lags = sorted({p for p,_,_ in indices})
        if lags!=([1112] if long else [472,524,588,716,872,1112]) or len(indices)!=count:
            raise ValueError('Changed timing labels')
        for lag in lags:
            hit = indices[lag,1,reuse]
            word = hit['rule']
            if len(word)!=16 or set(word)-set('LR') or any(
                    r['rule']!=word or int(r['end'])!=stop or int(r['start'])!=256
                    for (p,_,_),r in indices.items() if p==lag):
                raise ValueError('Unexpected timing rule or horizon')
            def change(key):
                ratios = []
                for trial in range(1,7):
                    base = sum(float(indices[lag,trial,m][key]) for m in controls)/len(controls)
                    ratios.append(float(indices[lag,trial,reuse][key])/base)
                return f'{100*(median(ratios)-1):+.2f}%'
            cells = [word, f'{lag:,}', f'{stop:,}', int(hit['sources']), int(hit['translations']),
                     change('check_s'), change('replay_s'), change('olean_bytes')]
            output.append('<tr>'+''.join(f'<td>{x}</td>' for x in cells)+'</tr>')
    return ''.join(output)


def direct_details(rows, details):
    """Check all new minimum and opening diagnostics against the selected records."""
    from generate_726 import trace
    local = {r['rule']:r.copy() for r in details}
    cohort = {r['rule']:r for r in rows if r['study']=='Frontier through 1296'}
    if len(details)!=31 or len(local)!=31 or set(cohort)!=set(local):
        raise ValueError('Unexpected direct replay roster')
    prefixes = {r['rule']:int(r['checked_prefix']) for r in rows if r['checked_prefix']}
    def offsets(w,n):
        return [j for j in range(1,len(w))
                if all(w[k%len(w)]==w[(j+k)%len(w)] for k in range(n))]
    unique,critical = [],[]
    loss = 0
    total_exact = total_line = 0
    for w,r in cohort.items():
        entry = local[w]
        origin = entry['seed_origin']
        lo,hi = int(r['min_visits']),int(entry['line_minimum'])
        if (not 1124<int(r['period'])<=1296 or prefixes.get(w)!=32768 or
                not 1<=lo<=hi<=int(r['period']) or
                (origin and (origin==w or prefixes.get(origin,0)<256 or len(w)!=len(origin)))):
            raise ValueError('Inconsistent direct replay evidence for '+w)
        if origin and trace(w,257)!=trace(origin,257):
            raise ValueError('Changed borrowed opening for '+w)
        exact,line = offsets(w,lo),offsets(w,hi)
        if (not exact or int(r['alternative'])!=exact[0] or
                entry['line_accepts']!=str(bool(line)).lower() or not set(line)<=set(exact)):
            raise ValueError('Changed offset comparison for '+w)
        if len(exact)==1:
            unique.append((w,lo,hi,exact))
        if not offsets(w,lo+1):
            critical.append(w)
        loss += int(line!=exact)
        total_exact += len(exact)
        total_line += len(line)
        entry.update(exact_offsets='|'.join(map(str,exact)),line_offsets='|'.join(map(str,line)),
                     offsets_lost=len(exact)-len(line))
    if ((total_exact,total_line,loss)!=(218,140,12) or
            unique!=[('LLLLLLLLLRLLLLRR',8,9,[1])] or critical!=['LLLLLLLLLRLLLLRR']):
        raise ValueError('Unexpected offset totals')
    return local


def cited(row, detail, sources, receipts):
    """Attach the evidence for this literal spelling at its original clock."""
    w = row['rule']
    receipt = receipts[w]
    if str(receipt['clock'])!=str(row['entrance_clock']):
        raise ValueError('Changed entrance clock for '+w)
    entry = {k:v for k,v in row.items() if k not in ('study','segmented_clock')}
    entry.update(detail)
    for k in ('rays','comparisons','distinct_sites','rectangle_sha256'):
        entry[k] = receipt[k]
    entry.update(upstream_sha256=sources[w]['sha256'], atlas_case=CASES+w+'.lean')
    return entry


def spacing_rows():
    """Summarise matching standalone segments. The two controls share a round."""
    from benchmark_spacing import MOVES, STRIDES, validate
    values = validate(HERE/'spacing-benchmark.csv')
    rows = []
    for method in 'CADEF':
        stride = STRIDES[method]
        cells = [f'{stride:,}',MOVES//stride+1]
        for key in ('check_s','replay_s','olean_bytes','check_rss_bytes','replay_rss_bytes'):
            samples,ratios = [],[]
            for i in range(1,7):
                base = (values[i,'A'][key]+values[i,'B'][key])/2
                v = base if method=='A' else values[i,method][key]
                samples.append(v)
                ratios.append(v/base)
            if key.endswith('_rss_bytes'):
                cells.append(f'{median(samples)/2**20:.1f}')
            else:
                factor = 1e6 if key.endswith('_s') else 1
                value = median(samples)*factor/MOVES
                delta = 'baseline' if method=='A' else f'{100*(median(ratios)-1):+.2f}%'
                cells.append(f'{value:.2f} <span>{delta}</span>')
        rows.append('<tr>'+''.join(f'<td>{x}</td>' for x in cells)+'</tr>')
    return ''.join(rows)


def generate(dest, rows, old_details, details726, hits726, details876, hits876, traces876,
             details1124, hits1124, traces1124, details1296):
    """Keep the four previous studies inspectable alongside the latest frontier."""
    sources = index('frontier1124-sources.csv', 'case', 35)
    receipts = index('frontier1124-replay.csv', 'rule', 35)
    new_sources = index('frontier1296-sources.csv', 'case', 31)
    new_receipts = index('frontier1296-replay.csv', 'rule', 31)
    direct = direct_details(rows, details1296)
    tiles = {r['rule']:r for r in old_details}
    previous = {r['rule'] for r in rows if r['study']=='Frontier through 576'}
    earlier, blocks726 = check_reuse(rows, details726, hits726, 726, 4096, 55)
    interval, blocks876 = check_reuse(rows, details876, hits876, 876, 8192, 45)
    frequent, blocks1124 = check_reuse(rows, details1124, hits1124, 1124, 16384, 35)
    if (len(old_details) != 77 or len(tiles) != 77 or set(tiles) != previous or
            set(new_sources) != set(direct) or set(new_receipts) != set(direct) or
            set(sources) != set(frequent) or set(receipts) != set(frequent)):
        raise ValueError('Inconsistent detail and receipt rosters')
    batch, additions, viewer = [], [], []
    for row in rows:
        w = row['rule']
        summary = dict.fromkeys(('exact_offsets','line_offsets','offsets_lost','line_minimum','line_accepts','seed_origin','source_blocks',
                                 'translated_blocks','turn_only','active_intervals','footprint_entries',
                                 'reused_moves','different_reads','all_different_blocks','layout','patches',
                                 'supplied','full_values','saved_values','changed_tiles','occupied_tiles'), '')
        if w in previous:
            summary.update(tiles[w])
            summary.update(old_profile(tiles[w]))
        elif w in earlier:
            summary.update(earlier[w])
        elif w in interval:
            summary.update(interval[w])
        elif w in frequent:
            summary.update(frequent[w])
            batch.append(cited(row, frequent[w], sources, receipts))
        elif w in direct:
            summary.update(direct[w])
            summary['reused_moves'] = 256 if summary['seed_origin'] else 0
            additions.append(cited(row, direct[w], new_sources, new_receipts))
        viewer.append({k:str(v) for k,v in (row | summary).items()})
    totals = Counter(r['blank_status'] for r in viewer)
    if (len(viewer) != 4880 or len(batch) != 35 or len(hits726) != 271 or
            len(additions)!=31 or sum(bool(r['seed_origin']) for r in additions)!=13 or
            sum(int(r['line_minimum'])>int(r['min_visits']) for r in additions)!=12 or
            sum(r['line_accepts']=='false' for r in additions)!=5 or
            len(hits876) != 1568 or len(hits1124) != 68 or
            totals != {'proved from blank':3174,'conditional on entrance':801,'survey only':905} or
            sum(r['reused_moves'] for r in earlier.values()) != 8176 or
            sum(r['reused_moves'] for r in interval.values()) != 27392 or
            sum(r['different_reads'] for r in interval.values()) != 6831 or
            sum(r['all_different_blocks']>0 for r in interval.values()) != 19 or
            sum(bool(r['seed_origin']) for r in batch) != 5 or
            sum(int(r['source_blocks']) for r in batch) != 2 or
            sum(int(r['active_intervals']) for r in batch) != 39 or
            sum(int(r['footprint_entries']) for r in batch) != 272 or
            sum(int(r['turn_only']) for r in batch) != 52 or
            sum(r['different_reads'] for r in batch) != 536 or
            sum(r['all_different_blocks'] for r in batch) != 9 or
            sum(r['reused_moves'] for r in batch) != 2368 or
            sum(bool(r['checked_prefix']) for r in viewer) != 781 or
            sum(int(r['checked_prefix'] or 0) for r in viewer) != 3140143 or
            sum(int(r['line_minimum'] or 0)>int(r['min_visits']) for r in viewer) != 142 or
            sum(r['line_accepts']=='false' for r in viewer) != 41 or
            sum(1 for r in viewer if r['priority']=='3' and not r['study'] and int(r['period'])<=1662)!=24):
        raise ValueError('The tracker template needs a new census')
    template = (HERE/'tracker.html.in').read_text().replace('TIMINGROWS',timing_rows())
    template = template.replace('SPACINGROWS',spacing_rows())
    for token, data in [('DATASET', viewer), ('TRANSLATIONS', blocks726 | blocks876 | blocks1124),
                        ('FREQUENCIES', frequency_profile(frequent,blocks1124)),
                        ('OBSERVATIONS', observations(hits876,traces876) |
                                         observations(hits1124,traces1124,16384))]:
        if template.count(token) != 1:
            raise ValueError('Missing data slot '+token)
        encoded = json.dumps(data, separators=(',',':')).replace('<',r'\u003c')
        template = template.replace(token, encoded)
    dest.mkdir(parents=True,exist_ok=False)
    write_csv(dest/'Atlas-31-verified.csv', additions)
    write_csv(dest/'Atlas-35-verified.csv', batch)
    write_csv(dest/'Atlas-1124-translations.csv', hits1124)
    (dest/'Atlas-progress-1296.html').write_text(template, encoding='utf-8')
