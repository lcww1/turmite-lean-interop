"""Build an offline explorer for 126 short walks and the two joint wraps."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_hundred as base

HEADER = """128 primitive rules from blank</div>
<h1>Two edges move at the period boundary</h1>
<p>In two walks, the last slide of the period both removes an edge and adds one.
Choose a wrap to see which cells move the edges. Compare it with an interior pair or
with a long wait for the first successful rectangle.</p>
<nav id="examples" aria-label="Compare four verified cases">
<button value="LLRRLLLRLRR">Joint wrap · 61</button>
<button value="LRRRRLRRRLLRRR">Joint wrap · 239</button>
<button value="LLRRLRLRRLL">Pair 32 + wrap 45</button>
<button value="LLRRRLRLLRLLLR">Wait · 6,425 moves</button></nav>"""

GROUPS = """
const paired=r=>r.run_bound-r.box_runs-Number(!inside(r));
const joint=r=>r.rule==='LLRRLLLRLRR'||r.rule==='LRRRRLRRRLLRRR';
const groups=[['All 128',()=>true],['Joint wraps',joint],['New 26',(_,i)=>i>=100&&i<126],
 ['First 14 of 26',(_,i)=>i>=100&&i<114],['Last 12 of 26',(_,i)=>i>=114&&i<126],
 ['Short sample',(_,i)=>i<126],['First 62',(_,i)=>i<62],['Next 38',(_,i)=>i>=62&&i<100],
 ['Paired changes',paired],['Changing wrap',r=>!inside(r)],['Two deductions',r=>r.run_bound-r.box_runs===2],
 ['Four distinct clocks',r=>r.clock>r.pose&&r.delay],['Immediate',r=>!r.delay],
 ['Prior cell inside',inside],['Other obstruction',r=>!inside(r)&&r.delay],['Longer than a period',r=>r.delay>r.period]]
 .map(([name,f],i)=>[i===0?name:name+' · '+rows.filter(f).length,f]);
"""

# Retain the exact state reached at the observation clock. Neither slider
# asks for times earlier than this. Never mutate the saved board.
START = """ const saved=origins.get(r);
 if(s<r.clock)throw Error('Start before the observation clock');
 let x=0,y=0,h=0,early;
 if(saved)({x,y,h}=saved);
 const field=new Map(saved?.tape),path=[];
 for(let i=saved?r.clock:0;i<s+p;i++){
   if(!saved&&i===r.clock)origins.set(r,{x,y,h,tape:new Map(field)});
"""

SOURCE = """ const j=rows.indexOf(r);
 const file=(j<62?'Short62':j<100?'Short38':j<126?'Short26':'WrapCases')+'/'+r.rule+'.lean';
 const src=document.createElement('a');src.textContent=file;
 if(j<100)src.href='https://github.com/lcww1/turmite-lean-interop/blob/44d64ccf0a847e0613cd535b6b2b88af718dc2ea/studies/atlas-cohort/'+file;
 else {
   src.href='#src-'+r.rule;
   src.onclick=()=>{el('src-'+r.rule).open=true};
 }
"""


def build():
    page = base.build()
    def put(a,b):
        nonlocal page
        if page.count(a)!=1:
            raise ValueError('Template changed near '+a[:70])
        page = page.replace(a,b)
    begin = page.index('rule,trace,primitive,period,')
    prior = page[begin:page.index('</script>',begin)]
    data,sections = prior,[]
    for name,folder,n in [('short26','Short26',26),('wrap-cases','WrapCases',2)]:
        export = (base.HERE/(name+'-verified.csv')).read_text()
        head,more = export.split('\n',1)
        if head!=prior.splitlines()[0] or len(more.splitlines())!=n:
            raise ValueError('Malformed '+name)
        data += more
        for row in csv.DictReader(StringIO(export)):
            word = row['rule']
            if not re.fullmatch('[LR]+',word):
                raise ValueError(word)
            path = base.HERE/folder
            files = [path/(word+'.lean')]
            if folder=='WrapCases':
                files.append(path/('First.lean' if word=='LLRRLLLRLRR' else 'Second.lean'))
            code = '\n'.join(p.read_text() for p in files)
            sections.append(f'<details id="src-{word}"><summary>{word}</summary>'
                            f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    rows = list(csv.DictReader(StringIO(data)))
    if (len(rows)!=128 or len({r['rule'] for r in rows})!=128 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in rows) or
            [sum(int(r[k]) for r in rows) for k in ('period','box_runs','run_bound','delay')]
            != [76506,2222,2284,27009]):
        raise ValueError('Changed sample')
    put(prior,data)
    put('Filter the 100 rules','Filter the 128 rules')
    put(page[page.index('100 primitive rules from blank'):page.index('</header>')],HEADER)
    put(base.GROUPS,GROUPS)
    put('||pairs.includes(p-1)', '||pairs.includes(p-1)!==joint(r)')
    put('function replay(r,s){','const origins=new Map();\nfunction replay(r,s){')
    put(page[page.index(' let x=0,y=0,h=0,early;'):page.index('   if(i===s)early')],START)
    put(page[page.index(' const published='):page.index(" el('facts').append")],SOURCE)
    put('Among these 100 primitive rules, 21 pass at the observation onset.',
        'Of 126 short paths and two selected joint wraps, 28 pass at the observation onset.')
    put('1,756','6,425')
    put('100*r.delay/1756','100*r.delay/6425')
    put(page[page.index('A paired wrap would'):page.index('Lean proves the accounting')],
        '''The 126 short paths have 49 changing wraps and nine pairs, all interior.
Each of the two additional paths has one pair at the wrap, so the same slide counts twice.
Together these 128 paths have 2,284 − 51 − 11 = 2,222 runs.
''')
    put('</style>', """pre{white-space:pre-wrap;overflow-wrap:anywhere;font:13px/1.42 monospace}
#source details{border-top:1px solid var(--rule);padding:6px 0}
#source summary{cursor:pointer;font:600 14px/1.4 monospace}
#source{scroll-margin:12px}</style>""")
    put('</main>', '''<section id="source"><h2>Lean sources for the 28 additions</h2>
<p>Each listing imports shared proofs. The two joint cases also import their blank replays.
Use the repository or source archive for dependencies. Links for the original 100 open GitHub.</p>'''+
        '\n'.join(sections)+'</section></main>')
    return page


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
