"""Offline path explorer for the short sample and the three selected examples."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_lines as prev

HERE = Path(__file__).resolve().parent
HEADING = """264 primitive rules from blank</div>
<h1>When does the rectangle catch up?</h1>
<p>On <code>LLLLLRRLRRLR</code>, positions translate 114 moves before readings.
The first passing rectangle takes another eight moves. The period is only 110.
<a href="extreme-visits.html">See the separate corner comparison ↗</a></p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LLLLLRRLRRLR">114 + 8 moves</button>
<button value="LLLLLLLRRLLRLLL">Period 54,280</button>
<button value="LLRRRLLLLRRLL">50 passes, then a gap</button>
<button value="LRRRRLRRRLLRRRLR">Two edges at once</button>
<button value="LRLLRRL">Two interruptions · 168</button>
<button value="LLRRRLRLRRLLLR">Three interruptions · 726</button>
<button value="LLLLLLRRLRRR">Nine interruptions · 98</button></nav>"""


def build():
    s = prev.build().split('<section id="source">')[0]+'<section id="source"></section></main></body></html>'
    # Link the previous 237 paths to their published sources. Packing all
    # old and new snapshot literals in the page would exceed 180 MiB.
    def put(old, new):
        nonlocal s
        if s.count(old)!=1:
            raise ValueError(old[:65])
        s = s.replace(old,new)

    start = s.index('rule,trace,primitive,period,')
    old = s[start:s.index('</script>',start)]
    rows = old.splitlines(keepends=True)
    sections = []
    for name,folder,n in [('short350','Short350',26)]:
        text = (HERE/(name+'-verified.csv')).read_text()
        data = text.splitlines(keepends=True)
        if data[0] != rows[0] or len(data)!=n+1:
            raise ValueError(name)
        rows[235:235] = data[1:]
        for row in csv.DictReader(StringIO(text)):
            w = row['rule']
            if not re.fullmatch('[LR]+',w):
                raise ValueError(w)
            code = (HERE/folder/(w+'.lean')).read_text()
            code = code[code.index('theorem proved :'):].split('\nend ')[0]
            if len(code)>4096:
                raise ValueError('Check proof excerpt for '+w)
            sections.append(f'<details id="src-{w}"><summary>{w}</summary>'
                            f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    target = (HERE/'gap328-verified.csv').read_text().splitlines(keepends=True)
    if len(target)!=2 or target[0]!=rows[0] or not target[1].startswith('LLRRRLLLLRRLL,'):
        raise ValueError('Wrong period-328 target')
    rows.append(target[1])
    gap = (HERE/'Gap328.lean').read_text()
    sections.append('<details id="src-LLRRRLLLLRRLL"><summary>LLRRRLLLLRRLL</summary>'
                    f'<pre>{html.escape(gap)}</pre><a href="#pick">Return to controls ↑</a></details>')
    data = ''.join(rows)
    records = list(csv.DictReader(StringIO(data)))
    if (len(records)!=264 or len({r['rule'] for r in records})!=264 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in records) or
            [sum(int(r[k]) for r in records) for k in ('period','box_runs','run_bound','delay')]
            != [252740,4589,4712,63787]):
        raise ValueError('Short350 totals')
    put(old,data)
    put(prev.HEADING,HEADING)
    put('Filter the 237 rules','Filter the 264 rules')
    put("j<234?'Short19':j<236?'WrapCases'", "j<234?'Short19':j<260?'Short350':j<262?'WrapCases'")
    put("['All 237',()=>true]", """['All 264',()=>true],['New 26',(_,i)=>i>=234&&i<260],
 ['First 13 of 26',(_,i)=>i>=234&&i<247],['Next 13 of 26',(_,i)=>i>=247&&i<260]""")
    put("['Short sample',(_,i)=>i<234]", "['Short sample',(_,i)=>i<260]")
    put('New 19','Previous 19')
    put('Of 234 short paths and three targeted cases, 52 pass at the observation onset.',
        'Of 260 short paths and four targeted cases, 58 pass at the observation onset.')
    put(s[s.index('The 234 short paths'):s.index('Lean proves the accounting')],
        """The 260 short paths have 102 changing wraps and seventeen paired slides, all interior.
Two further paths each have a pair at the wrap, so the same slide counts twice.
The period-98 and period-328 cases have neither deduction. Across the 264 paths,
4,712 − 104 − 19 = 4,589 runs. Rectangle times below record the first pass.
The period-726 and period-328 cases can later fail at every lag.
""")
    put("if(j<100)src.href=", "if(j<234||(j>=260&&j<263))src.href=")
    put("44d64ccf0a847e0613cd535b6b2b88af718dc2ea","1321e526e06674cd2728a975cf56f44e0aee400a")
    put("const src=document.createElement('a');src.textContent=file;",
        "const src=document.createElement('a');src.textContent=j===263?'Gap328.lean':file;")
    put('Only LLRRRLRLRRLLLR later fails at every lag, from 101,501 through 102,012 inclusive.',
        'Two paths later fail at every lag. LLRRRLRLRRLLLR does so at 101,501–102,012 '
        'and LLRRRLLLLRRLL at 508,773–509,044, both inclusive.')
    put('function replay(r,s){',"""function gap(r){
 return r.rule==='LLRRRLRLRRLLLR'?[101501,102013]:r.rule==='LLRRRLLLLRRLL'?[508773,509045]:null;
}
function replay(r,s){""")
    put("const lost=r.rule==='LLRRRLRLRRLLLR'&&s>=101501&&s<102013;",
        "const lost=!!gap(r)&&s>=gap(r)[0]&&s<gap(r)[1];")
    put("r.rule==='LLRRRLRLRRLLLR'&&s<101501?", "gap(r)&&s<gap(r)[0]?")
    put("'The next interruption begins at 101,501 and clears at 102,013.'",
        "'The next interruption begins at '+num(gap(r)[0])+' and clears at '+num(gap(r)[1])+'.'")
    put("for(const [id,t] of [['loss',101501],['clear',102013]]){",
        "const [a0,b0]=gap(r)||[0,0]; for(const [id,t] of [['loss',a0],['clear',b0]]){")
    put("el(id).hidden=r.rule!=='LLRRRLRLRRLLLR'", "el(id).hidden=!gap(r)")
    put("r.rule==='LLRRRLRLRRLLLR'?102012:r.rectangle-1", "gap(r)?b0-1:r.rectangle-1")
    put('Delay &nbsp; / &nbsp; 6,425','Delay &nbsp; / &nbsp; 8,418')
    put('100*r.delay/6425','100*r.delay/8418')
    put("['Two short waits',","['Later interruptions',r=>!!gap(r)],['Two short waits',")
    put('<section id="source">','<section id="source"><h2>Proofs for 26 additions and the period-328 return</h2>'
        '<p>Each excerpt uses declarations from its file in <code>studies/atlas-cohort/Short350</code>. '
        'The last listing is <code>Gap328.lean</code>. The source archive contains the full inputs. Earlier cases link to GitHub.</p>')
    put('</section></main>', '\n'.join(sections)+'</section></main>')
    return s


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
