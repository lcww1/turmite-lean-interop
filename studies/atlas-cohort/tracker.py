"""Create the offline ledger, a cited 55-rule CSV and the 271 translated blocks."""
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
    if len(records) != 55 or len(table) != 55:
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


def generate(dest, rows, old_details, new_details, hits):
    """Join the two most recent cohorts to the ledger, checking the per-rule totals."""
    sources = index('frontier726-sources.csv', 'case')
    receipts = index('frontier726-replay.csv', 'rule')
    tiles = {r['rule']:r for r in old_details}
    local = {r['rule']:r for r in new_details}
    previous = {r['rule'] for r in rows if r['study']=='Frontier through 576'}
    new = {r['rule'] for r in rows if r['study']=='Frontier through 726'}
    prefixes = {r['rule'] for r in rows if r['checked_prefix']}
    if (len(old_details) != 77 or len(tiles) != 77 or set(tiles) != previous or
            len(new_details) != 55 or set(sources) != new or set(local) != new or
            set(receipts) != new or len(prefixes) != 670):
        raise ValueError('Inconsistent detail and receipt rosters')
    by_word = defaultdict(list)
    targets = set()
    for h in hits:
        w = h['rule']
        a, b, dx, dy, sites = (int(h[k]) for k in ('earlier','later','dx','dy','sites'))
        if (w not in new or not 256 <= a < b <= 4080 or a%16 or b%16 or not (dx or dy)
                or not 1 <= sites <= 16 or (w,b) in targets):
            raise ValueError('Invalid translated interval for '+w)
        targets.add((w,b))
        by_word[w].append(h)
    batch, viewer = [], []
    for row in rows:
        w = row['rule']
        summary = dict.fromkeys(('line_minimum','line_accepts','seed_origin','translated_blocks',
                                 'footprint_entries','reused_moves','layout','patches','supplied',
                                 'full_values','saved_values','changed_tiles','occupied_tiles'), '')
        if w in previous:
            summary.update(tiles[w])
            summary.update(old_profile(tiles[w]))
        if w in new:
            details = local[w]
            origin = details['seed_origin']
            blocks = int(details['translated_blocks'])
            if ((origin and (origin not in prefixes or origin == w)) or
                    blocks != len(by_word[w]) or int(row['checked_prefix']) != 4096 or
                    sum(int(h['sites']) for h in by_word[w]) != int(details['footprint_entries'])):
                raise ValueError('Inconsistent reuse evidence for '+w)
            count = 16*blocks + (256 if origin else 0)
            summary.update(details, reused_moves=count)
            entry = {k:v for k,v in row.items() if k not in ('study','segmented_clock')}
            entry.update(details, reused_moves=count)
            for k in ('rays','comparisons','distinct_sites','rectangle_sha256'):
                entry[k] = receipts[w][k]
            entry.update(upstream_sha256=sources[w]['sha256'], atlas_case=CASES+w+'.lean')
            batch.append(entry)
        viewer.append({k:str(v) for k,v in (row | summary).items()})
    totals = Counter(r['blank_status'] for r in viewer)
    if (len(viewer) != 4880 or len(batch) != 55 or len(hits) != 271 or len(targets) != 271 or
            totals != {'proved from blank':3174,'conditional on entrance':690,'survey only':1016} or
            sum(bool(r['seed_origin']) for r in batch) != 15 or
            sum(int(r['translated_blocks'])>0 for r in batch) != 43 or
            sum(int(r['footprint_entries']) for r in batch) != 2499 or
            sum(r['reused_moves'] for r in batch) != 8176 or
            sum(int(r['checked_prefix'] or 0) for r in viewer) != 703023 or
            sum(int(r['line_minimum'] or 0)>int(r['min_visits']) for r in viewer) != 83 or
            sum(r['line_accepts']=='false' for r in viewer) != 14 or
            sum(1 for r in viewer if r['priority']=='3' and not r['study'] and int(r['period'])<=876)!=45):
        raise ValueError('The tracker template needs a new census')
    template = (HERE/'tracker.html.in').read_text()
    for token, data in [('DATASET', viewer), ('TRANSLATIONS', by_word)]:
        if template.count(token) != 1:
            raise ValueError('Missing data slot '+token)
        encoded = json.dumps(data, separators=(',',':')).replace('<',r'\u003c')
        template = template.replace(token, encoded)
    dest.mkdir(parents=True,exist_ok=False)
    write_csv(dest/'Atlas-55-verified.csv', batch)
    write_csv(dest/'Atlas-271-translations.csv', hits)
    (dest/'Atlas-progress-726.html').write_text(template, encoding='utf-8')
