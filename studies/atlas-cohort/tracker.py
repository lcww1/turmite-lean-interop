"""Create an offline viewer and a cited 106-row CSV from the checked study exports."""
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
    if len(records) != 106 or len(table) != 106:
        raise ValueError('Invalid roster in '+name)
    return table


def generate(dest, rows, profile):
    """Use the study ledger in survey order and the per-checkpoint Lean export."""
    sources = index('frontier420-sources.csv', 'case')
    receipts = index('frontier420-replay.csv', 'rule')
    tiles = defaultdict(dict)
    for r in profile:
        clock = int(r['clock'])
        if clock in tiles[r['rule']]:
            raise ValueError('Repeated checkpoint')
        tiles[r['rule']][clock] = (int(r['changed_tiles']), int(r['occupied_tiles']))
    new = {r['rule'] for r in rows if r['study']=='Frontier through 420'}
    if set(sources) != new or set(tiles) != new or set(receipts) != new:
        raise ValueError('Inconsistent checkpoint and receipt rosters')
    batch, viewer = [], []
    for row in rows:
        w = row['rule']
        summary = dict.fromkeys(('patch_values','full_values','saved_values'), '')
        if w in new:
            entry = {k:v for k,v in row.items() if k not in ('study','segmented_clock')}
            for k in ('rays','comparisons','distinct_sites','rectangle_sha256'):
                entry[k] = receipts[w][k]
            entry.update(upstream_sha256=sources[w]['sha256'], atlas_case=CASES+w+'.lean')
            if list(tiles[w]) != [512,768,1024]:
                raise ValueError('Missing or out-of-order checkpoint for '+w)
            for t,(changed,full) in tiles[w].items():
                entry[f'changed_tiles_{t}'] = changed
                entry[f'occupied_tiles_{t}'] = full
            count = sum(pair[0] for pair in tiles[w].values())
            full = sum(pair[1] for pair in tiles[w].values())
            summary.update(patch_values=count, full_values=full, saved_values=full-count)
            batch.append(entry | summary)
        viewer.append({k:str(v) for k,v in (row | summary).items()})
    totals = Counter(r['blank_status'] for r in viewer)
    if (len(viewer) != 4880 or len(batch)!=106 or
            totals != {'proved from blank':3174,'conditional on entrance':558,'survey only':1148} or
            [sum(r[k] for r in batch) for k in ('patch_values','full_values')] != [402,424] or
            sum(r['saved_values']>0 for r in batch)!=16 or
            sum(1 for r in viewer if r['priority']=='3' and not r['study'] and int(r['period'])<=576)!=77):
        raise ValueError('The tracker template needs a new census')
    template = (HERE/'tracker.html.in').read_text()
    if template.count('DATASET') != 1:
        raise ValueError('Missing data slot')
    data = json.dumps(viewer, separators=(',',':')).replace('<',r'\u003c')
    dest.mkdir(parents=True,exist_ok=False)
    with (dest/'Atlas-106-verified.csv').open('x', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=list(batch[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(batch)
    (dest/'Atlas-progress-420.html').write_text(template.replace('DATASET', data), encoding='utf-8')
