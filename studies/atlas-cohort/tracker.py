"""Create an offline viewer and a cited 77-row CSV from the checked study exports."""
from collections import Counter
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
    if len(records) != 77 or len(table) != 77:
        raise ValueError('Invalid roster in '+name)
    return table


def generate(dest, rows, profile):
    """Use the study ledger in survey order and the per-checkpoint Lean export."""
    sources = index('frontier576-sources.csv', 'case')
    receipts = index('frontier576-replay.csv', 'rule')
    tiles = {r['rule']:r for r in profile}
    if len(tiles)!=len(profile):
        raise ValueError('Repeated rule in Lean checkpoint export')
    new = {r['rule'] for r in rows if r['study']=='Frontier through 576'}
    if set(sources) != new or set(tiles) != new or set(receipts) != new:
        raise ValueError('Inconsistent checkpoint and receipt rosters')
    batch, viewer = [], []
    for row in rows:
        w = row['rule']
        summary = dict.fromkeys(('line_minimum','line_accepts','layout','patches',
                                 'supplied','full_values','saved_values'), '')
        if w in new:
            entry = {k:v for k,v in row.items() if k not in ('study','segmented_clock')}
            for k in ('rays','comparisons','distinct_sites','rectangle_sha256'):
                entry[k] = receipts[w][k]
            entry.update(upstream_sha256=sources[w]['sha256'], atlas_case=CASES+w+'.lean')
            costs = tiles[w]
            for k in ('line_minimum','line_accepts','layout','patches','supplied'):
                summary[k] = costs[k]
            used = total = 0
            for t,a,b,mode in zip(range(512,2049,256), costs['changed_tiles'].split('|'),
                                  costs['occupied_tiles'].split('|'), costs['layout'], strict=True):
                entry[f'changed_tiles_{t}'] = int(a)
                entry[f'occupied_tiles_{t}'] = int(b)
                total += int(b)
                used += {'P':int(a),'F':int(b)}[mode]
            if used != int(costs['supplied']) or costs['layout'].count('P') != int(costs['patches']):
                raise ValueError('Changed schedule for '+w)
            summary.update(full_values=total, saved_values=total-used)
            batch.append(entry | summary)
        profile_cols = {k:tiles[w][k] if w in new else '' for k in ('changed_tiles','occupied_tiles')}
        viewer.append({k:str(v) for k,v in (row | summary | profile_cols).items()})
    totals = Counter(r['blank_status'] for r in viewer)
    if (len(viewer) != 4880 or len(batch)!=77 or
            totals != {'proved from blank':3174,'conditional on entrance':635,'survey only':1071} or
            [sum(int(r[k]) for r in batch) for k in ('supplied','full_values','patches')] != [1072,1174,55] or
            sum(r['saved_values']>0 for r in batch)!=36 or
            sum(int(r['line_minimum'])>int(r['min_visits']) for r in batch)!=50 or
            sum(r['line_accepts']=='false' for r in batch)!=12 or
            sum(1 for r in viewer if r['priority']=='3' and not r['study'] and int(r['period'])<=726)!=55):
        raise ValueError('The tracker template needs a new census')
    template = (HERE/'tracker.html.in').read_text()
    if template.count('DATASET') != 1:
        raise ValueError('Missing data slot')
    data = json.dumps(viewer, separators=(',',':')).replace('<',r'\u003c')
    dest.mkdir(parents=True,exist_ok=False)
    with (dest/'Atlas-77-verified.csv').open('x', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=list(batch[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(batch)
    (dest/'Atlas-progress-576.html').write_text(template.replace('DATASET', data), encoding='utf-8')
