"""Build the offline 403-path comparison, including the two very long periods."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_2000 as prev

HERE=Path(__file__).resolve().parent
HEADING="""403 primitive rules from blank</div>
<h1>How long can the rectangle lag behind?</h1>
<p>The largest delay here is 9,404 moves after observations settle. On another walk,
the path translates 1,694 moves before the readings do. Both records occur on the two longest periods in this sample.
<a href="ten.html">Compare the ten simultaneous interruptions ↗</a></p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LLRLRLLLLRLRLR">86 passes, then a gap</button>
<button value="LLRLRRLLRLLLLLL">790,488 moves · 1,681 runs</button>
<button value="LRLRLRLRRRRRLLL">9,404 extra moves</button>
<button value="LLRRRLLRLRLLLRR">Ten interrupted lags · 172</button>
""" + prev.HEADING[prev.HEADING.index('<button'):]


def build():
    s=prev.build()

    def put(before,after):
        nonlocal s
        if s.count(before)!=1:
            raise ValueError(before[:70])
        s=s.replace(before,after)

    start=s.index('rule,trace,primitive,period,')
    old=s[start:s.index('</script>',start)]
    lines=old.splitlines(keepends=True)
    for file,i,n in [('short2500-verified.csv',382,15),('short-2500-wide.csv',401,2),('ten-entry.csv',403,1)]:
        add=(HERE/file).read_text().splitlines(keepends=True)
        if len(add)!=n+1 or add[0]!=lines[0]:
            raise ValueError(file)
        lines[i:i]=add[1:]
    data=''.join(lines)
    rows=list(csv.DictReader(StringIO(data)))
    if (len(rows)!=403 or len({r['rule'] for r in rows})!=403 or
        not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
        any(r['primitive']!='1' or r['outcome']!='flexible' for r in rows) or
        [sum(int(r[k]) for r in rows) for k in ('period','box_runs','run_bound','delay')]
            != [1380082,10330,10515,140775]):
        raise ValueError('Sample403 totals')
    snippets=[]
    for j in [*range(381,396),400,401,402]:
        w=rows[j]['rule']
        if not re.fullmatch('[LR]+',w):
            raise ValueError(w)
        folder='Short2500' if j<396 else 'Short2500Wide' if j<402 else 'Ten'
        name='Gap' if w=='LLRLRLLLLRLRLR' else w
        file=f'{folder}/{name}.lean'
        if folder=='Short2500' and name!='Gap':
            batch,= [p for p in (HERE/folder).glob('Batch*.lean') if f'namespace {w}\n' in p.read_text()]
            file=f'{folder}/{batch.name}'
            code=batch.read_text().split(f'namespace {w}\n')[1].split(f'\nend {w}')[0]
        else:
            code=(HERE/file).read_text()
        key='def result' if 'Batch' in file else 'theorem spectrum' if name=='Gap' else 'theorem evidence' if 'theorem evidence' in code else 'theorem proved'
        part=code[code.index(key):].split('\n\n')[0]
        if len(part)>4096:
            raise ValueError(file)
        snippets.append(f'<details id="src-{w}"><summary>{file}</summary><pre>{html.escape(part)}</pre>'
                        '<a href="#pick">Return to controls ↑</a></details>')
    put(old,data)
    put(prev.HEADING,HEADING)
    put('Filter the 385 rules','Filter the 403 rules')
    put("const file=j===384?'Gap328.lean':", """const file=j===402?'Ten/'+r.rule+'.lean':j>=400?'Short2500Wide/'+r.rule+'.lean':
   j===399?'Gap328.lean':r.rule==='LLRLRLLLLRLRLR'?'Short2500/Gap.lean':""")
    put("j<381?'Short2000':j<383?", "j<381?'Short2000':j<396?'Short2500':j<398?")
    put("if(j<364||j>=381)src.href=", "if(j<364||(j>=396&&j<400))src.href=")
    put("['All 385',()=>true],['New 17',", """['All 403',()=>true],['New 17',(_,i)=>i>=381&&i<396||i===400||i===401],
 ['First nine',(_,i)=>i>=381&&i<388||i===400||i===401],['Next eight',(_,i)=>i>=388&&i<396],
 ['Long periods',(_,i)=>i===400||i===401],['Ten-way peak',(_,i)=>i===402],
 ['Previous 17',""")
    put("['Short sample',(_,i)=>i<381]", "['Short sample',(_,i)=>i<396||i===400||i===401]")
    put('Of 381 short paths and four targeted cases, 82 pass at the observation onset.',
        'Of 398 short paths and five targeted cases, 85 pass at the observation onset.')
    put('Across the 385 paths, the bound totals 8,217. Subtract 154 changing wraps and',
        'Across the 403 paths, the bound totals 10,515. Subtract 161 changing wraps and')
    put('23 paired slides to get 8,040 runs.', '24 paired slides to get 10,330 runs.')
    put('[508773,509045]:null;',"[508773,509045]:r.rule==='LLRLRLLLLRLRLR'?[2261597,2261729]:null;")
    put('function replay(r,s){',"""function replay(r,s){
 if(longCase(r))return longTrace(r).frame(s);
 if(origins.size>2&&!origins.has(r))origins.clear();""")
    put(s[s.index('function inspectWindows(r){'):s.index(' if(runs!==r.box_runs')],
        (HERE/'long_windows.js').read_text()+"""
function inspectWindows(r){
 const p=r.period,{box,point,paint,runs,wrap,pairs}=boxesFor(r);
""")
    put('const a=boxes[i],b=boxes[i+1],out=points[i],added=points[i+p],',
        'const a=box(i),b=box(i+1),out=point(i),added=point(i+p),')
    a=s.index("    '<polyline fill=",s.index('function inspectWindows'))
    put(s[a:s.index('    rect(b,',a)],'    paint(i,p+1)+\n')
    a=s.index(" '<polyline stroke=",s.index('function draw(r,s)'))
    put(s[a:s.index(" '<circle cx=",a)]," (path.raster||"+s[a:s.index(" '<circle cx=",a)].rstrip()[:-1]+")+\n")
    put('<h2>Proofs for the 17 additions</h2>', '<h2>Proofs for the latest 18 walks</h2>'
        '<p>Files are relative to <code>studies/atlas-cohort</code> in the source archive. '
        'For wide walks the diagram paints each departure on a bitmap and maintains extrema with sliding queues.</p>'
        + '\n'.join(snippets) + '<h2>Previous 17 additions</h2>')
    return s


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',required=True,type=Path)
    p.parse_args().output.write_text(build())
