"""Create the offline ledger, a cited 45-rule CSV and the 1,568 translated blocks."""
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CASES = ('https://github.com/lcww1/turmite-highway-atlas/blob/'
         '538579ebb13f1449365c057ee58bd7f2aa61fea6/data/frontier/lean/Cases/')


def index(name, key):
    with (HERE/name).open() as stream:
        records = list(csv.DictReader(stream))
    table = {r[key]:r for r in records}
    if len(records) != 45 or len(table) != 45:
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
                prefixes.get(w) != stop or len(blocks) != int(entry['translated_blocks']) or
                sum(int(h['sites']) for h in blocks) != int(entry['footprint_entries'])):
            raise ValueError('Inconsistent reuse evidence for '+w)
        entry['reused_moves'] = 16*len(blocks) + (256 if origin else 0)
        if lag == 876:
            differences = [int(h['different']) for h in blocks]
            if (any(d < 0 or d > 16 for d in differences) or
                    sum(d > 0 for d in differences) != int(entry['turn_only']) or
                    len({int(h['earlier']) for h in blocks}) != int(entry['source_blocks']) or
                    len({int(h['later'])//256 for h in blocks}) != int(entry['active_intervals'])):
                raise ValueError('Inconsistent turn and read comparison for '+w)
            entry.update(different_reads=sum(differences), all_different_blocks=differences.count(16))
    return local, by_word


def observations(hits, traces):
    """Match every displayed pose and phase to a separate blank replay."""
    from generate_726 import trace
    result = defaultdict(dict)
    cache = {}
    for hit,row in zip(hits,traces,strict=True):
        w = hit['rule']
        if any(row[k]!=hit[k] for k in ('rule','earlier','later')):
            raise ValueError('Trace out of order')
        if w not in cache:
            cache[w] = trace(w,8193)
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


def generate(dest, rows, old_details, new_details, hits, details876, hits876, traces):
    """Keep the two previous studies inspectable alongside the latest frontier."""
    sources = index('frontier876-sources.csv', 'case')
    receipts = index('frontier876-replay.csv', 'rule')
    tiles = {r['rule']:r for r in old_details}
    previous = {r['rule'] for r in rows if r['study']=='Frontier through 576'}
    earlier, blocks726 = check_reuse(rows, new_details, hits, 726, 4096, 55)
    latest, blocks876 = check_reuse(rows, details876, hits876, 876, 8192, 45)
    if (len(old_details) != 77 or len(tiles) != 77 or set(tiles) != previous or
            set(sources) != set(latest) or set(receipts) != set(latest)):
        raise ValueError('Inconsistent detail and receipt rosters')
    batch, viewer = [], []
    for row in rows:
        w = row['rule']
        summary = dict.fromkeys(('line_minimum','line_accepts','seed_origin','source_blocks',
                                 'translated_blocks','turn_only','active_intervals','footprint_entries',
                                 'reused_moves','different_reads','all_different_blocks','layout','patches',
                                 'supplied','full_values','saved_values','changed_tiles','occupied_tiles'), '')
        if w in previous:
            summary.update(tiles[w])
            summary.update(old_profile(tiles[w]))
        elif w in earlier:
            summary.update(earlier[w])
        elif w in latest:
            summary.update(latest[w])
            entry = {k:v for k,v in row.items() if k not in ('study','segmented_clock')}
            entry.update(latest[w])
            for k in ('rays','comparisons','distinct_sites','rectangle_sha256'):
                entry[k] = receipts[w][k]
            entry.update(upstream_sha256=sources[w]['sha256'], atlas_case=CASES+w+'.lean')
            batch.append(entry)
        viewer.append({k:str(v) for k,v in (row | summary).items()})
    totals = Counter(r['blank_status'] for r in viewer)
    if (len(viewer) != 4880 or len(batch) != 45 or len(hits) != 271 or len(hits876) != 1568 or
            totals != {'proved from blank':3174,'conditional on entrance':735,'survey only':971} or
            sum(r['reused_moves'] for r in earlier.values()) != 8176 or
            sum(bool(r['seed_origin']) for r in batch) != 9 or
            sum(int(r['source_blocks']) for r in batch) != 980 or
            sum(int(r['active_intervals']) for r in batch) != 652 or
            sum(int(r['footprint_entries']) for r in batch) != 15335 or
            sum(int(r['turn_only']) for r in batch) != 973 or
            sum(r['different_reads'] for r in batch) != 6831 or
            sum(r['all_different_blocks'] > 0 for r in batch) != 19 or
            sum(r['reused_moves'] for r in batch) != 27392 or
            sum(bool(r['checked_prefix']) for r in viewer) != 715 or
            sum(int(r['checked_prefix'] or 0) for r in viewer) != 1137199 or
            sum(int(r['line_minimum'] or 0)>int(r['min_visits']) for r in viewer) != 106 or
            sum(r['line_accepts']=='false' for r in viewer) != 23 or
            sum(1 for r in viewer if r['priority']=='3' and not r['study'] and int(r['period'])<=1124)!=35):
        raise ValueError('The tracker template needs a new census')
    template = (HERE/'tracker.html.in').read_text()
    for token, data in [('DATASET', viewer), ('TRANSLATIONS', blocks726 | blocks876),
                        ('OBSERVATIONS', observations(hits876,traces))]:
        if template.count(token) != 1:
            raise ValueError('Missing data slot '+token)
        encoded = json.dumps(data, separators=(',',':')).replace('<',r'\u003c')
        template = template.replace(token, encoded)
    dest.mkdir(parents=True,exist_ok=False)
    write_csv(dest/'Atlas-45-verified.csv', batch)
    write_csv(dest/'Atlas-876-translations.csv', hits876)
    (dest/'Atlas-progress-876.html').write_text(template, encoding='utf-8')
