"""Build the offline ledger, linked study readers and frequency exports."""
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


def direct_details(rows, details, lag=1296):
    """Check all new minimum and opening diagnostics against the selected records."""
    from generate_726 import trace
    start, stop, size, counts = {
        1296: (1124,32768,31,(218,140,12)),
        1662: (1296,65536,24,(178,110,13)),
        2060: (1662,131072,19,(148,71,15)),
        3048: (2060,262144,14,(119,55,10)),
        3884: (3048,524288,11,(70,30,7)),
        35252: (24504,524288,2,(21,11,1)),
        24504: (12396,524288,2,(16,7,1)),
        12396: (6668,524288,6,(53,25,4)),
        6668: (3884,1048576,7,(62,28,5)),
    }[lag]
    local = {r['rule']:r.copy() for r in details}
    cohort = {r['rule']:r for r in rows if r['study']==f'Frontier through {lag}'}
    if len(details)!=size or len(local)!=size or set(cohort)!=set(local):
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
        if (not start<int(r['period'])<=lag or prefixes.get(w)!=stop or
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
        if lag in (1662,2060,3048,3884,6668,12396,24504,35252):
            limits = [next(n for n in range(len(w)) if w[n]!=w[(n+j)%len(w)])
                      for j in range(1,len(w))]
            if entry['phase_limits']!='|'.join(map(str,limits)):
                raise ValueError('Changed phase limits for '+w)
        loss += int(line!=exact)
        total_exact += len(exact)
        total_line += len(line)
        entry.update(exact_offsets='|'.join(map(str,exact)),line_offsets='|'.join(map(str,line)),
                     offsets_lost=len(exact)-len(line))
    if (total_exact,total_line,loss)!=counts or (lag in (1662,3048,3884,6668,12396,24504,35252) and (unique or critical)):
        raise ValueError('Unexpected counts at '+str(lag))
    if lag==1296 and (unique!=[('LLLLLLLLLRLLLLRR',8,9,[1])] or critical!=['LLLLLLLLLRLLLLRR']):
        raise ValueError('Unexpected offset totals')
    if lag==2060 and (unique or critical!=['LLLRLLRRLRLLRLLL']):
        raise ValueError('Unexpected critical rule')
    return local


def cited(row, detail, sources, receipts):
    """Attach the evidence for this literal spelling at its original clock."""
    w = row['rule']
    receipt = receipts[w]
    if str(receipt['clock'])!=str(row['entrance_clock']):
        raise ValueError('Changed entrance clock for '+w)
    entry = {k:v for k,v in row.items() if k not in ('study','segmented_clock','family_clock')}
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


def cross_rows():
    """Use the same within-round reference as the timing audit."""
    from benchmark_cross import TARGETS, paired, validate
    values = validate(HERE/'cross-benchmark.csv')
    rows = []
    for w,(_,n,_,_) in TARGETS.items():
        for i,step in enumerate((256,512,1024)):
            cells = [w,f'{n:,}',f'{step:,}']
            for key in ('check_s','replay_s','olean_bytes'):
                samples,ratios,_ = paired(values,w,key)
                value = median(r[i] for r in samples)
                delta = 'baseline' if i==0 else f'{100*(median(r[i] for r in ratios)-1):+.2f}%'
                fmt = f'{value:,.0f}' if key=='olean_bytes' else f'{value:.3f}'
                cells.append(f'{fmt} <span>{delta}</span>')
            rows.append('<tr>'+''.join(f'<td>{x}</td>' for x in cells)+'</tr>')
    return ''.join(rows)


def onset_panels(rows):
    """Reconstruct 178–180 and their translates for the offline illustration."""
    from generate_sparse import walk
    word = 'LLLLLLLLRRR'
    [r] = [r for r in rows if r['rule']==word]
    if (r['blank_status'],r['segmented_clock'],r['period'],r['dx'],r['dy'])!=(
            'proved from blank','179','156','2','2'):
        raise ValueError('Changed eleven-letter record')
    _,states = walk(word,336,1,1)
    panels = []
    for i in (178,179,180):
        south = 0 if i==180 else -1
        a,b = states[i], states[i+156]
        if (b[0][:2]!=(a[0][0]+2,a[0][1]+2) or
                (a[0][2]==b[0][2])!=(i>178)):
            raise ValueError('Changed pose')
        cells = []
        for y in range(5,south-1,-1):
            for x in range(1,6):
                cells.append([x,y,a[1].get((x,y),0),b[1].get((x+2,y+2),0)])
        if [z for z in cells if z[2]!=z[3]]!={178:[[1,-1,10,5]],179:[[1,-1,0,6]],180:[]}[i]:
            raise ValueError('Unexpected phase discrepancy')
        panels.append(dict(t=i,first=a[0],second=b[0],cells=cells))
    return panels


def module_rows():
    """Median within-round comparison for the four-module sharing experiment."""
    from benchmark_modules import paired, validate
    values = validate(HERE/'modules-benchmark.csv')
    rows = []
    for i,title in enumerate(('Local','Tiles','Tiles + seams')):
        cells = [title]
        for key in ('source_bytes','olean_bytes','part_olean_bytes','check_s','replay_s','import_rss_bytes'):
            samples, ratios, _ = paired(values,key)
            median_value = median(s[i] for s in samples)
            delta = 'reference' if not i else f'{100*(median(s[i] for s in ratios)-1):+.2f}%'
            if key.endswith('_s'):
                result = f'{median_value:.3f}'
            elif key.endswith('_rss_bytes'):
                result = f'{median_value/2**20:.2f}'
            else:
                result = f'{median_value:,.0f}'
            cells.append(f'{result} <span>{delta}</span>')
        rows.append('<tr>'+''.join(f'<td>{x}</td>' for x in cells)+'</tr>')
    return ''.join(rows)


def pair_panels(rows):
    """Use one coordinate system for both walks and their translated comparisons."""
    from generate_sparse import walk
    from verify_pair259 import CASES
    from verify_pair_all import span
    result = []
    for c in CASES:
        [r] = [row for row in rows if row['rule']==c.word]
        if (r['blank_status'],r['segmented_clock'],r['period'],r['dx'],r['dy'])!=(
                'proved from blank',str(c.events),str(c.p),'1','1'):
            raise ValueError('Changed shared rectangle record')
        _,states = walk(c.word,315+c.p,1,1)
        frames = []
        for t in range(189,316):
            (x,y,h),a = states[t]
            (u,v,g),b = states[t+c.p]
            path = [states[j][0][:2] for j in range(t,t+c.p)]
            xs,ys = zip(*path)
            box = min(xs),max(xs),min(ys),max(ys)
            cells = [[i,j,a.get((i,j),0),b.get((i+1,j+1),0)]
                     for j in range(max(ys),min(ys)-1,-1) for i in range(min(xs),max(xs)+1)]
            bad = [z for z in cells if z[2]!=z[3]]
            if ((c.events<=t<259 and ([1,-1,1,4] not in bad or (1,-1) in path)) or
                    (t>=259 and bad) or (t>=c.position and (u,v)!=(x+1,y+1)) or
                    (t>c.position and h!=g) or
                    (t>=c.events and a.get((x,y),0)!=b.get((u,v),0)) or
                    (t==259 and (box!=(2,5,-1,5) or (x,y,h)!=(2,3,1) or
                                  a[x,y]!=(9 if c.p==78 else 8)))):
                raise ValueError('Changed paired comparison at '+str(t))
            frames.append(dict(head=(x,y,h),read=a.get((x,y),0),later=b.get((u,v),0),
                               box=box,cells=cells))
        result.append(dict(word=c.word,lag=c.p,start=c.position,events=c.events,frames=frames))
    for t in range(259,316):
        l,r = (c['frames'][t-189]['box'] for c in result)
        if tuple(f(x,y) for x,y,f in zip(l,r,(min,max,min,max)))!=span(t-259,t-259):
            raise ValueError('Changed departure hull')
    return result


def comparison(states,t,lag,d):
    """Two pre-write tape fragments aligned by the highway displacement (d, d)."""
    poses = [states[j][0] for j in (t,t+lag)]
    (x,y,_),(u,v,_) = poses
    a,b = states[t][1],states[t+lag][1]
    reads = a.get((x,y),0),b.get((u,v),0)
    path = [states[i][0][:2] for i in range(t,t+lag)]
    xs,ys = zip(*path)
    box = min(xs),max(xs),min(ys),max(ys)
    cells = [[i,j,a.get((i,j),0),b.get((i+d,j+d),0)]
             for j in range(max(ys),min(ys)-1,-1) for i in range(min(xs),max(xs)+1)]
    return dict(t=t,poses=poses,reads=reads,cells=cells,box=box),path


def thirteen_panels(rows):
    """Reconstruct the first agreement and the last forced corner at drift (2, 2)."""
    from generate_sparse import walk
    word = 'LLLLLLRRRRLRL'
    [r] = [r for r in rows if r['rule']==word]
    if (r['blank_status'],r['segmented_clock'],r['period'],r['dx'],r['dy'])!=(
            'proved from blank','233','180','2','2'):
        raise ValueError('Changed thirteen-letter record')
    _,states = walk(word,471,1,1)
    mismatches = {210:(11,1),222:(12,2),224:(0,2),230:(0,3),232:(1,3)}
    panels = []
    for t in range(209,292):
        panel,path = comparison(states,t,180,2)
        (x,y,h),(u,v,g) = panel['poses']
        a,b = panel['reads']
        differences = [z for z in panel['cells'] if z[2]!=z[3]]
        if (((x+2,y+2)==(u,v))!=(t>=210) or (h==g)!=(t>=211) or
                (t>=210 and (a,b)!=mismatches.get(t,(a,a))) or
                (t>=211 and word[a]!=word[b]) or
                (t==233 and differences!=[[1,-1,1,4],[1,-2,5,10],[2,-2,2,4]]) or
                (233<t<291 and differences!=[[1,-1,1,4]]) or
                (233<=t<291 and (path[290-t]!=(1,3) or path[302-t]!=(3,-1) or
                                 any(tuple(z[:2]) in path for z in differences))) or
                (t==291 and (panel['box']!=(2,6,-1,6) or differences))):
            raise ValueError('Changed thirteen-letter comparison at '+str(t))
        panels.append(panel)
    return panels


def four_panels(rows):
    """Recompute the departure boxes and both pre-write tapes for the illustration."""
    from generate_sparse import walk
    word = 'LLLLLRRLLRLL'
    [r] = [r for r in rows if r['rule']==word]
    if (r['blank_status'],r['segmented_clock'],r['period'],r['dx'],r['dy'])!=(
            'proved from blank','187','74','1','1'):
        raise ValueError('Changed twelve-letter record')
    _,states = walk(word,297,1,1)
    panels = []
    for t in range(161,224):
        panel,path = comparison(states,t,74,1)
        (x,y,h),(u,v,g) = panel['poses']
        reads = panel['reads']
        differences = [z for z in panel['cells'] if z[2]!=z[3]]
        if (((x+1,y+1)==(u,v))!=(t>=162) or (h==g)!=(t>=163) or
                (t>=162 and (reads[0]!=reads[1])!=(t in (162,178,180,186))) or
                (t>=163 and word[reads[0]]!=word[reads[1]]) or
                (187<=t<223 and (differences!=[[1,-1,0,3]] or path[222-t]!=(1,3)
                                 or path[254-t]!=(3,-1) or (1,-1) in path)) or
                (t==223 and (panel['box']!=(2,5,-1,5) or differences))):
            raise ValueError('Changed twelve-letter comparison at '+str(t))
        panels.append(panel)
    return panels


def family_rows(viewer):
    """Tie the two new Atlas rows to the one-right-turn formulas."""
    records = {r['rule']:r for r in viewer if r['study']=='Single right family'}
    if (set(records)!={'L'*k+'R' for k in (10,11)} or
            {r['rule'] for r in viewer if r['family_clock']}!=set(records)):
        raise ValueError('Changed family roster')
    output = []
    for k in (10,11):
        r = records['L'*k+'R']
        lag = 16*k+4
        if (r['priority'],r['blank_status'],r['outcome'],r['period'],r['dx'],r['dy'],
                r['min_visits'],r['alternative'],r['family_clock'])!=(
                '4','proved from blank','flexible',str(lag),'-2','-2',str(k-1),'1',str(24*k+7)):
            raise ValueError('Changed family entry '+r['rule'])
        t = 24*k+6
        cells = [k,lag,t,t+1,t+1,t+2]
        output.append('<tr>'+''.join(f'<td>{x}</td>' for x in cells)+'</tr>')
    return ''.join(output)


def balanced_rows():
    """Complement the earlier exploratory result with the two paired trials."""
    from benchmark_balance import summary, validate
    rows = []
    for clock in (4194304,8388608):
        for e in summary(validate(clock)):
            cells = [f'{clock:,}',e['module'],e['stage'],
                     *(f"{e[m+'_s']:.3f}" for m in 'ABC'),
                     *(f"{e[m+'_mib']:,.1f}" for m in 'ABC')]
            rows.append('<tr>'+''.join(f'<td>{x}</td>' for x in cells)+'</tr>')
    return ''.join(rows)


def repack_rows():
    """Keep whole-frame and 16-row measurements paired within each round."""
    from benchmark_repack import summary, validate
    rows = []
    for e in summary(validate(HERE/'repack-benchmark.csv')):
        cells = [e['module'],e['stage'],str(e['rounds']),
                 f"{e['A_s']:.3f}",f"{e['B_s']:.3f}",f"{e['time_pct']:+.2f}%",
                 f"{e['A_mib']:,.1f}",f"{e['B_mib']:,.1f}",f"{e['rss_pct']:+.2f}%",
                 f"{e['C_s']:.3f}",f"{e['C_mib']:,.1f}"]
        rows.append('<tr>'+''.join(f'<td>{x}</td>' for x in cells)+'</tr>')
    return ''.join(rows)


def incremental_rows():
    """Rebuilds after editing a value used only by Part0 and Part1."""
    from benchmark_incremental import paired, validate
    values = validate(HERE/'incremental-benchmark.csv')
    rows = []
    for i,title in enumerate(('Local','Global','Pairs')):
        cells = [title]
        for key in ('source_bytes','single_olean_bytes','full_olean_bytes',
                    'two_import_modules','two_import_s','two_modules','two_s'):
            if key.endswith('_modules'):
                counts = {values[t,'ACD'[i]][key] for t in range(1,5)}
                if len(counts)!=1:
                    raise ValueError('Inconsistent rebuild counts')
                cells.append(str(counts.pop()))
                continue
            samples, ratios, _ = paired(values,key)
            value = median(s[i] for s in samples)
            result = f'{value:.3f}' if key.endswith('_s') else f'{value:,.0f}'
            delta = 'reference' if not i else f'{100*(median(s[i] for s in ratios)-1):+,.2f}%'
            cells.append(f'{result} <span>{delta}</span>')
        rows.append('<tr>'+''.join(f'<td>{x}</td>' for x in cells)+'</tr>')
    return ''.join(rows)


def generate(dest, rows, old_details, details726, hits726, details876, hits876, traces876,
             details1124, hits1124, traces1124, details1296, details1662, details2060, details3048,
             details3884, details6668, details12396, details24504, details35252):
    """Keep the previous studies inspectable alongside the latest frontier."""
    sources = index('frontier1124-sources.csv', 'case', 35)
    receipts = index('frontier1124-replay.csv', 'rule', 35)
    new_sources = index('frontier1296-sources.csv', 'case', 31)
    new_receipts = index('frontier1296-replay.csv', 'rule', 31)
    direct = direct_details(rows, details1296)
    latest_sources = index('frontier1662-sources.csv', 'case', 24)
    latest_receipts = index('frontier1662-replay.csv', 'rule', 24)
    latest = direct_details(rows, details1662, 1662)
    new_batch = direct_details(rows, details2060, 2060)
    sources2060 = index('frontier2060-sources.csv', 'case', 19)
    receipts2060 = index('frontier2060-replay.csv', 'rule', 19)
    if set(sources2060)!=set(new_batch) or set(receipts2060)!=set(new_batch):
        raise ValueError('Changed source or receipt roster')
    newest = []
    batch3048 = direct_details(rows, details3048, 3048)
    sources3048 = index('frontier3048-sources.csv', 'case', 14)
    receipts3048 = index('frontier3048-replay.csv', 'rule', 14)
    if set(sources3048)!=set(batch3048) or set(receipts3048)!=set(batch3048):
        raise ValueError('Changed source or receipt roster through 3048')
    cited3048 = []
    batch3884 = direct_details(rows, details3884, 3884)
    sources3884 = index('frontier3884-sources.csv', 'case', 11)
    receipts3884 = index('frontier3884-replay.csv', 'rule', 11)
    if set(sources3884)!=set(batch3884) or set(receipts3884)!=set(batch3884):
        raise ValueError('Changed source or receipt roster through 3884')
    cited3884 = []
    batch6668 = direct_details(rows, details6668, 6668)
    sources6668 = index('frontier6668-sources.csv', 'case', 7)
    receipts6668 = index('frontier6668-replay.csv', 'rule', 7)
    if set(sources6668)!=set(batch6668) or set(receipts6668)!=set(batch6668):
        raise ValueError('Changed source or receipt roster through 6668')
    cited6668 = []
    batch12396 = direct_details(rows, details12396, 12396)
    sources12396 = index('frontier12396-sources.csv', 'case', 6)
    receipts12396 = index('frontier12396-replay.csv', 'rule', 6)
    if set(sources12396)!=set(batch12396) or set(receipts12396)!=set(batch12396):
        raise ValueError('Changed source or receipt roster through 12396')
    cited12396 = []
    batch24504 = direct_details(rows, details24504, 24504)
    sources24504 = index('frontier24504-sources.csv', 'case', 2)
    receipts24504 = index('frontier24504-replay.csv', 'rule', 2)
    if set(sources24504)!=set(batch24504) or set(receipts24504)!=set(batch24504):
        raise ValueError('Changed source or receipt roster through 24504')
    cited24504 = []
    batch35252 = direct_details(rows, details35252, 35252)
    sources35252 = index('frontier35252-sources.csv', 'case', 2)
    receipts35252 = index('frontier35252-replay.csv', 'rule', 2)
    if set(sources35252)!=set(batch35252) or set(receipts35252)!=set(batch35252):
        raise ValueError('Changed source or receipt roster through 35252')
    cited35252 = []
    tiles = {r['rule']:r for r in old_details}
    previous = {r['rule'] for r in rows if r['study']=='Frontier through 576'}
    earlier, blocks726 = check_reuse(rows, details726, hits726, 726, 4096, 55)
    interval, blocks876 = check_reuse(rows, details876, hits876, 876, 8192, 45)
    frequent, blocks1124 = check_reuse(rows, details1124, hits1124, 1124, 16384, 35)
    if (len(old_details) != 77 or len(tiles) != 77 or set(tiles) != previous or
            set(latest_sources) != set(latest) or set(latest_receipts) != set(latest) or
            set(new_sources) != set(direct) or set(new_receipts) != set(direct) or
            set(sources) != set(frequent) or set(receipts) != set(frequent)):
        raise ValueError('Inconsistent detail and receipt rosters')
    batch, additions, current, viewer = [], [], [], []
    for row in rows:
        w = row['rule']
        summary = dict.fromkeys(('phase_limits','exact_offsets','line_offsets','offsets_lost','line_minimum','line_accepts','seed_origin','source_blocks',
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
        elif w in latest:
            summary.update(latest[w])
            summary['reused_moves'] = 256 if summary['seed_origin'] else 0
            current.append(cited(row,latest[w],latest_sources,latest_receipts))
        elif w in new_batch:
            summary.update(new_batch[w])
            summary['reused_moves'] = 256 if summary['seed_origin'] else 0
            newest.append(cited(row,new_batch[w],sources2060,receipts2060))
        elif w in batch3048:
            summary.update(batch3048[w])
            summary['reused_moves'] = 256 if summary['seed_origin'] else 0
            cited3048.append(cited(row,batch3048[w],sources3048,receipts3048))
        elif w in batch3884:
            summary.update(batch3884[w])
            summary['reused_moves'] = 256 if summary['seed_origin'] else 0
            cited3884.append(cited(row,batch3884[w],sources3884,receipts3884))
        elif w in batch6668:
            summary.update(batch6668[w])
            summary['reused_moves'] = 0
            cited6668.append(cited(row,batch6668[w],sources6668,receipts6668))
        elif w in batch12396:
            summary.update(batch12396[w])
            summary['reused_moves'] = 0
            cited12396.append(cited(row,batch12396[w],sources12396,receipts12396))
        elif w in batch24504:
            summary.update(batch24504[w])
            summary['reused_moves'] = 0
            cited24504.append(cited(row,batch24504[w],sources24504,receipts24504))
        elif w in batch35252:
            summary.update(batch35252[w])
            summary['reused_moves'] = 0
            cited35252.append(cited(row,batch35252[w],sources35252,receipts35252))
        viewer.append({k:str(v) for k,v in (row | summary).items()})
    totals = Counter(r['blank_status'] for r in viewer)
    if (len(viewer) != 4880 or len(batch) != 35 or len(hits726) != 271 or
            len(cited12396)!=6 or sum(bool(r['seed_origin']) for r in cited12396)!=2 or
            sum(int(r['entrance_clock']) for r in cited12396)!=10296553309 or
            sum(int(r['line_minimum'])>int(r['min_visits']) for r in cited12396)!=4 or
            sum(r['line_accepts']=='false' for r in cited12396)!=1 or
            len(cited24504)!=2 or sum(bool(r['seed_origin']) for r in cited24504)!=0 or
            sum(int(r['entrance_clock']) for r in cited24504)!=3128626189 or
            sum(int(r['line_minimum'])>int(r['min_visits']) for r in cited24504)!=1 or
            sum(r['line_accepts']=='false' for r in cited24504)!=1 or
            len(cited35252)!=2 or sum(bool(r['seed_origin']) for r in cited35252)!=0 or
            sum(int(r['entrance_clock']) for r in cited35252)!=2503353290 or
            sum(int(r['line_minimum'])>int(r['min_visits']) for r in cited35252)!=1 or
            sum(r['line_accepts']=='false' for r in cited35252)!=1 or
            len(cited6668)!=7 or any(r['seed_origin'] for r in cited6668) or
            sum(int(r['entrance_clock']) for r in cited6668)!=17404838004 or
            sum(int(r['line_minimum'])>int(r['min_visits']) for r in cited6668)!=5 or
            sum(r['line_accepts']=='false' for r in cited6668)!=2 or
            len(cited3884)!=11 or sum(bool(r['seed_origin']) for r in cited3884)!=4 or
            sum(int(r['entrance_clock']) for r in cited3884)!=27604701803 or
            sum(int(r['line_minimum'])>int(r['min_visits']) for r in cited3884)!=8 or
            sum(r['line_accepts']=='false' for r in cited3884)!=4 or
            len(cited3048)!=14 or sum(bool(r['seed_origin']) for r in cited3048)!=1 or
            sum(int(r['entrance_clock']) for r in cited3048)!=41318492106 or
            sum(int(r['line_minimum'])>int(r['min_visits']) for r in cited3048)!=10 or
            sum(r['line_accepts']=='false' for r in cited3048)!=4 or
            len(newest)!=19 or sum(bool(r['seed_origin']) for r in newest)!=2 or
            sum(int(r['line_minimum'])>int(r['min_visits']) for r in newest)!=15 or
            sum(r['line_accepts']=='false' for r in newest)!=3 or
            len(current)!=24 or sum(bool(r['seed_origin']) for r in current)!=3 or
            sum(int(r['line_minimum'])>int(r['min_visits']) for r in current)!=13 or
            sum(r['line_accepts']=='false' for r in current)!=3 or
            len(additions)!=31 or sum(bool(r['seed_origin']) for r in additions)!=13 or
            sum(int(r['line_minimum'])>int(r['min_visits']) for r in additions)!=12 or
            sum(r['line_accepts']=='false' for r in additions)!=5 or
            len(hits876) != 1568 or len(hits1124) != 68 or
            totals != {'proved from blank':3635,'conditional on entrance':885,'survey only':360} or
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
            sum(bool(r['checked_prefix']) for r in viewer) != 866 or
            sum(int(r['checked_prefix'] or 0) for r in viewer) != 206571834 or
            sum(int(r['line_minimum'] or 0)>int(r['min_visits']) for r in viewer) != 199 or
            sum(bool(r['line_minimum']) for r in viewer) != 328 or
            sum(r['line_accepts']=='false' for r in viewer) != 60 or
            sum(int(r['remaining_moves'] or 0) for r in viewer)!=1675117632779 or
            [r['rule'] for r in viewer if r['checked_prefix']=='102375435']!=['LLRRRRLRRLRLRLRR'] or
            sum(1 for r in viewer if r['priority']=='3' and not r['study'])!=0 or
            sum(r['study']=='Short 62' for r in viewer)!=62 or
            [r['rule'] for r in viewer if r['remaining_moves']=='0']!=['LLRRRRLRRLRLRLRR'] or
            [r['rule'] for r in viewer if r['priority']=='3' and r['blank_status']=='proved from blank']
                !=['LLRRRRLRRLRLRLRR'] or
            [r['rule'] for r in viewer if r['study']=='Period 328']!=['LLRRRLLLLRRLL'] or
            [r['rule'] for r in viewer if r['study']=='Gain finish']!=['LLRRLLR'] or
            [r['rule'] for r in viewer if r['study']=='Ten interruptions']!=['LLRRRLLRLRLLLRR'] or
            sum(r['study']=='Through 4M' for r in viewer)!=8 or
            {r['rule'] for r in viewer if r['study']=='More length residues'}!=
                {'LLRRLRRRLRLLL','LRLRLRRRRLLRLRL'} or
            sum(r['study']=='Through 3.5M' for r in viewer)!=7 or
            {r['rule'] for r in viewer if r['study']=='Length residues'}!=
                {'LLLRRRLLRRRLRLRR','LRLRLRRLLRLLLRRR'} or
            sum(r['study']=='Through 3M' for r in viewer)!=13 or
            {r['rule'] for r in viewer if r['study']=='Grouped residues'}!=
                {'LRLRLRRLLLRLRRRR','LLLLRLLLRRLRRLLL'} or
            sum(r['study']=='Through 2.5M' for r in viewer)!=17 or
            sum(r['study']=='Through 2M' for r in viewer)!=17 or
            sum(r['study']=='Through 1.6M' for r in viewer)!=20 or
            sum(r['study']=='Corner switch' for r in viewer)!=1 or
            sum(r['study']=='Through 1.3M' for r in viewer)!=17 or
            sum(r['study']=='Through 1M' for r in viewer)!=20 or
            sum(r['study']=='Through 700k' for r in viewer)!=22 or
            sum(r['study']=='Through 508349' for r in viewer)!=25 or
            sum(r['study']=='Through 350k' for r in viewer)!=26 or
            sum(r['study']=='Short 19' for r in viewer)!=19 or
            [r['rule'] for r in viewer if r['study']=='Rigid 19']!=['LLRRLRRLRLRLR'] or
            sum(r['study']=='Short 18' for r in viewer)!=18 or
            [r['rule'] for r in viewer if r['study']=='Rigid 18']!=['LLRRLRRLRLR'] or
            sum(r['study']=='Short 16' for r in viewer)!=16 or
            [r['rule'] for r in viewer if r['study']=='Rigid 16']!=['LRRLRLRLLLRLRLR'] or
            sum(r['study']=='Short 30' for r in viewer)!=30 or
            [r['rule'] for r in viewer if r['study']=='Rigid 30']!=['LLLLLRLRRLLRLLR'] or
            sum(r['study']=='Short 25' for r in viewer)!=25 or
            sum(r['study']=='Rigid 25' for r in viewer)!=1 or
            [r['rule'] for r in viewer if r['study']=='Gap return']!=['LLLLLLRRLRRR'] or
            sum(r['study']=='Short 26' for r in viewer)!=26 or
            sum(r['study']=='Joint wraps' for r in viewer)!=2 or
            sum(r['study']=='Rigid short' for r in viewer)!=1 or
            sum(r['study']=='Short 38' for r in viewer)!=38 or
            sum(r['study']=='LR powers' for r in viewer)!=5):
        raise ValueError('The tracker template needs a new census')
    template = (HERE/'tracker.html.in').read_text().replace('TIMINGROWS',timing_rows())
    template = template.replace('SPACINGROWS',spacing_rows())
    template = template.replace('CROSSROWS',cross_rows())
    template = template.replace('MODULEROWS',module_rows())
    template = template.replace('INCREMENTALROWS',incremental_rows())
    template = template.replace('REPACKROWS',repack_rows())
    template = template.replace('BALANCEDROWS',balanced_rows())
    template = template.replace('FAMILYROWS',family_rows(viewer))
    with (HERE/'llrl-bands.csv').open() as f:
        bands = [[int(r[k] or 0) for k in ('first_multiplier','last_multiplier',
                  'failed_from','failed_until')] for r in csv.DictReader(f)]
    for token, data in [('LLRLBANDS',bands), ('THIRTEENDATA',thirteen_panels(viewer)), ('PAIRDATA',pair_panels(viewer)), ('FOURDATA',four_panels(viewer)), ('ONSETDATA', onset_panels(viewer)), ('DATASET', viewer), ('TRANSLATIONS', blocks726 | blocks876 | blocks1124),
                        ('FREQUENCIES', frequency_profile(frequent,blocks1124)),
                        ('OBSERVATIONS', observations(hits876,traces876) |
                                         observations(hits1124,traces1124,16384))]:
        if template.count(token) != 1:
            raise ValueError('Missing data slot '+token)
        encoded = json.dumps(data, separators=(',',':')).replace('<',r'\u003c')
        template = template.replace(token, encoded)
    dest.mkdir(parents=True,exist_ok=False)
    from opposite_view import build as opposite, site_view
    (dest/'gap-scan.csv').write_bytes((HERE/'gap-scan.csv').read_bytes())
    (dest/'site-runs.html').write_text(site_view(), encoding='utf-8')
    (dest/'opposite.html').write_text(opposite(), encoding='utf-8')
    for name in ('contacts','geometry','north','south','scan','runs'):
        file = 'opposite-'+name+'.csv'
        (dest/file).write_bytes((HERE/file).read_bytes())
    from corner_history import build as corners
    (dest/"corner-history.html").write_text(corners(), encoding="utf-8")
    (dest/"corner-history.json").write_bytes((HERE/"corner-history.json").read_bytes())
    from drift_lines import build as lines
    (dest/'drift-lines.html').write_text(lines(), encoding='utf-8')
    (dest/'drift-lines.csv').write_bytes((HERE/'drift-lines.csv').read_bytes())
    from extreme_visits import build as extremes
    (dest/'extreme-visits.html').write_text(extremes(), encoding='utf-8')
    from residue_view import build as period_reader
    (dest/'residues.html').write_text(period_reader(), encoding='utf-8')
    from cost_view import build as comparison_costs
    (dest/'minima.html').write_text(comparison_costs(), encoding='utf-8')
    from explore_4000 import build as short4000
    from covers import build as cover_reader
    (dest/'paths437.html').write_text(short4000(), encoding='utf-8')
    (dest/'covers.html').write_text(cover_reader(), encoding='utf-8')
    for file in ('short4000-verified.csv','spatial437.csv','next-length.csv',
                 'next-4500000.csv','loss1662.csv','loss1662-details.csv'):
        (dest/file).write_bytes((HERE/file).read_bytes())
    from explore_3500 import build as short3500
    from loss260 import build as loss260
    (dest/'paths427.html').write_text(short3500(), encoding='utf-8')
    (dest/'loss260.html').write_text(loss260(), encoding='utf-8')
    for file in ('short3500-verified.csv','spatial427.csv','by-length.csv','by-length-timings.csv',
                 'next-4000000.csv','mature-timings.csv','comparison-minima.csv','wait-covers.csv'):
        (dest/file).write_bytes((HERE/file).read_bytes())
    from explore_3000 import build as short3000
    from waits import build as waits
    (dest/'paths418.html').write_text(short3000(), encoding='utf-8')
    (dest/'waits.html').write_text(waits(), encoding='utf-8')
    for file in ('waits45.csv','waits-intervals.csv','short3000-verified.csv','spatial418.csv',
                 'grouped.csv','next-3500000.csv','spatial-cost18.csv','spatial-probes18.csv','residue-readings.csv',
                 'spatial-length18.csv','spatial-length-probes.csv'):
        (dest/file).write_bytes((HERE/file).read_bytes())
    from explore_2500 import build as short2500
    from ten import build as ten
    (dest/'paths403.html').write_text(short2500(), encoding='utf-8')
    (dest/'ten.html').write_text(ten(), encoding='utf-8')
    for data in ('short2500-verified.csv','short-2500-wide.csv','spatial403.csv','ten-entry.csv',
                 'ten-spans.csv','ten-sites.csv','ten-schedule.csv','ten-failures.csv','spatial-probes20.csv','spatial-cost20.csv','next-3000000.csv'):
        (dest/data).write_bytes((HERE/data).read_bytes())
    from explore_2000 import build as short2000
    from five import build as peak
    (dest/'paths385.html').write_text(short2000(), encoding='utf-8')
    (dest/'five.html').write_text(peak(), encoding='utf-8')
    for data in ('short2000-verified.csv','spatial385.csv','peaks-five.csv'):
        (dest/data).write_bytes((HERE/data).read_bytes())
    from explore_1600 import build as short1600
    from switch56 import build as joined
    (dest/'paths368.html').write_text(short1600(), encoding='utf-8')
    (dest/'switch56.html').write_text(joined(), encoding='utf-8')
    for data in ('short1600-verified.csv','spatial368.csv','losses56.csv','trace56.csv','contacts56.csv'):
        (dest/data).write_bytes((HERE/data).read_bytes())
    from explore_1300 import build as short1300
    from switch48 import build as switch
    (dest/'paths348.html').write_text(short1300(), encoding='utf-8')
    (dest/'switch48.html').write_text(switch(), encoding='utf-8')
    for data in ('short1300-verified.csv','spatial348.csv','losses48.csv','changes48.csv'):
        (dest/data).write_bytes((HERE/data).read_bytes())
    from explore_million import build as short_million
    (dest/'paths331.html').write_text(short_million(), encoding='utf-8')
    (dest/'short-million-verified.csv').write_bytes((HERE/'short-million-verified.csv').read_bytes())
    from ray_losses import build as ray
    (dest/'ray-losses.html').write_text(ray(), encoding='utf-8')
    (dest/'losses40.csv').write_bytes((HERE/'losses40.csv').read_bytes())
    from explore_700 import build as short700
    (dest/'paths311.html').write_text(short700(), encoding='utf-8')
    (dest/'short700-verified.csv').write_bytes((HERE/'short700-verified.csv').read_bytes())
    from joint_losses import build as tied
    (dest/'joint-losses.html').write_text(tied(), encoding='utf-8')
    (dest/'losses32.csv').write_bytes((HERE/'losses32.csv').read_bytes())
    from explore_508 import build as short508
    (dest/'paths289.html').write_text(short508(), encoding='utf-8')
    (dest/'short508-verified.csv').write_bytes((HERE/'short508-verified.csv').read_bytes())
    from corner_losses import build as losses
    (dest/'corner-losses.html').write_text(losses(), encoding='utf-8')
    (dest/'losses27.csv').write_bytes((HERE/'losses27.csv').read_bytes())
    from explore_350 import build as short350
    (dest/'paths264.html').write_text(short350(), encoding='utf-8')
    (dest/'gap328-verified.csv').write_bytes((HERE/'gap328-verified.csv').read_bytes())
    (dest/'short350-verified.csv').write_bytes((HERE/'short350-verified.csv').read_bytes())
    from explore_lines import build as sample
    (dest/'paths237.html').write_text(sample(), encoding='utf-8')
    from gap726_view import build as columns
    (dest/'gap726.html').write_text(columns(), encoding='utf-8')
    for name in ('gap726-bands.csv','gap726-contacts.csv','gap726-cells.csv','gap726-geometry.csv'):
        (dest/name).write_bytes((HERE/name).read_bytes())
    from explore_columns import build as latest
    (dest/'paths200.html').write_text(latest(), encoding='utf-8')
    from marked196_view import build as marked
    (dest/'marked196.html').write_text(marked(), encoding='utf-8')
    for name in ('marked196-bands.csv','marked196-contacts.csv','marked196-cells.csv','marked196-geometry.csv','return92-bands.csv'):
        (dest/name).write_bytes((HERE/name).read_bytes())
    from explore_corners import build as corner_paths
    (dest/'paths184.html').write_text(corner_paths(), encoding='utf-8')
    from return60_view import build as corners
    (dest/'return60.html').write_text(corners(),encoding='utf-8')
    for name in ('return60-bands.csv','return60-geometry.csv'):
        (dest/name).write_bytes((HERE/name).read_bytes())
    from explore_returns import build as paths
    (dest/'paths154.html').write_text(paths(), encoding='utf-8')
    from explore_more import build as extended
    (dest/'paths128.html').write_text(extended(), encoding='utf-8')
    from explore_hundred import build
    (dest/'hundred.html').write_text(build(), encoding='utf-8')
    (dest/'short62.html').write_bytes((HERE/'short62.html').read_bytes())
    (dest/'last-failure.html').write_bytes((HERE/'last-failure.html').read_bytes())
    write_csv(dest/'Atlas-2-35252.csv', cited35252)
    write_csv(dest/'Atlas-2-verified.csv', cited24504)
    write_csv(dest/'Atlas-6-verified.csv', cited12396)
    write_csv(dest/'Atlas-7-verified.csv', cited6668)
    write_csv(dest/'Atlas-11-verified.csv', cited3884)
    write_csv(dest/'Atlas-14-verified.csv', cited3048)
    write_csv(dest/'Atlas-19-verified.csv', newest)
    write_csv(dest/'Atlas-24-verified.csv', current)
    write_csv(dest/'Atlas-31-verified.csv', additions)
    write_csv(dest/'Atlas-35-verified.csv', batch)
    write_csv(dest/'Atlas-1124-translations.csv', hits1124)
    (dest/'Atlas-progress-Covers.html').write_text(template, encoding='utf-8')
