"""Offline path explorer for the short sample and the three selected examples."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_corners as prev

HERE = Path(__file__).resolve().parent
HEADING = """200 primitive rules from blank</div>
<h1>How a moving path changes its box</h1>
<p>On <code>LLRRRLRLRRLLLR</code> the first 726-move rectangle works at move 101,327.
It fails again for 512 starts. <a href="gap726.html">Follow all three interruptions ↗</a></p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LLRRRLRLRRLLLR">Three interruptions · 726</button>
<button value="LLRRLRLRRLLL">Period 46 · final L</button>
<button value="LLRRLRLRRLLR">Period 46 · final R</button>
<button value="LLLLLRLLLRLRLLR">Shared corner · 196</button>
<button value="LLLLLLRRLRRR">Nine interruptions · 98</button></nav>"""


def build():
    s = prev.build()
    def put(old, new):
        nonlocal s
        if s.count(old)!=1:
            raise ValueError(old[:65])
        s = s.replace(old,new)

    start = s.index('rule,trace,primitive,period,')
    old = s[start:s.index('</script>',start)]
    rows = old.splitlines(keepends=True)
    sections = []
    for name,folder,n in [('short16','Short16',16)]:
        text = (HERE/(name+'-verified.csv')).read_text()
        data = text.splitlines(keepends=True)
        if data[0] != rows[0] or len(data)!=n+1:
            raise ValueError(name)
        rows[182:182] = data[1:]
        for row in csv.DictReader(StringIO(text)):
            w = row['rule']
            if not re.fullmatch('[LR]+',w):
                raise ValueError(w)
            code = (HERE/folder/(w+'.lean')).read_text()
            sections.append(f'<details id="src-{w}"><summary>{w}</summary>'
                            f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    data = ''.join(rows)
    records = list(csv.DictReader(StringIO(data)))
    if (len(records)!=200 or len({r['rule'] for r in records})!=200 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in records) or
            [sum(int(r[k]) for r in records) for k in ('period','box_runs','run_bound','delay')]
            != [154464,3487,3584,53088]):
        raise ValueError('Short16 totals')
    put(old,data)
    put(prev.HEADING,HEADING)
    put('Filter the 184 rules','Filter the 200 rules')
    put("j<181?'Short30':j<183?'WrapCases'", "j<181?'Short30':j<197?'Short16':j<199?'WrapCases'")
    put("['All 184',()=>true]", """['All 200',()=>true],['New 16',(_,i)=>i>=181&&i<197],
 ['First 7 of 16',(_,i)=>i>=181&&i<188],['Next 9 of 16',(_,i)=>i>=188&&i<197]""")
    put("['Short sample',(_,i)=>i<181]", "['Short sample',(_,i)=>i<197]")
    put('New 30','Previous 30')
    put('Of 181 short paths and three targeted cases, 37 pass at the observation onset.',
        'Of 197 short paths and three targeted cases, 40 pass at the observation onset.')
    put(s[s.index('The 181 short paths'):s.index('Lean proves the accounting')],
        """The 197 short paths have 77 changing wraps and sixteen paired slides, all interior.
Two further paths each have a pair at the wrap, so the same slide counts twice.
The 98-move example has neither deduction. Across the 200 paths,
3,584 − 79 − 18 = 3,487 runs. Rectangle times below record the first pass.
A later interruption occurs on LLRRRLRLRRLLLR.
""")
    # The former sample had a single threshold for each any-lag verdict.
    # This sample includes the period-726 interruption after first success.
    with (HERE/'gap726-bands.csv').open() as f:
        base = [(int(a['failed_from']),int(a['failed_until'])) for a in csv.DictReader(f)
                if a['first_multiplier']=='1']
    if base != [(0,27),(201,713)]:
        raise ValueError('Changed base schedule')
    put('For these rules Lean proves that a rectangle exists at some lag exactly from the fourth clock onwards. The least lag works at every such start.',
        'The fourth clock is the first start admitting a rectangle at any lag. Only LLRRRLRLRRLLLR later fails at every lag, from 101,501 through 102,012 inclusive. Whenever some lag works, the least lag works.')
    put('if((s<r.rectangle)!==!!clashes.length)',"""const lost=r.rule==='LLRRRLRLRRLLLR'&&s>=101501&&s<102013;
 if((s<r.rectangle||lost)!==!!clashes.length)""")
    put("""agree. Every later start also works at lag '+num(r.period)+'.';""",
        """agree. '+(r.rule==='LLRRRLRLRRLLLR'&&s<101501?
   'The next interruption begins at 101,501 and clears at 102,013.':
   'Every later start also works at lag '+num(r.period)+'.');""")
    put("""['last',r.rectangle-1]""", """['last',r.rule==='LLRRRLRLRRLLLR'?102012:r.rectangle-1]""")
    put('<button id="pass">First pass</button>',
        '<button id="pass">First pass</button><button id="loss">Loss</button><button id="clear">Recovery</button>')
    put(" const slider=el('slider');", """ for(const [id,t] of [['loss',101501],['clear',102013]]){
  el(id).hidden=r.rule!=='LLRRRLRLRRLLLR';el(id).onclick=()=>draw(r,t);
  el(id).setAttribute('aria-pressed',s===t);
 }
 const slider=el('slider');""")
    put('Lean sources for the 84 additions','Lean sources for the 100 additions')
    put('</section></main>', '\n'.join(sections)+'</section></main>')
    return s


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
