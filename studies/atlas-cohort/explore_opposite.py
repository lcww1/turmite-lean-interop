"""Offline path explorer for the short sample and the three selected examples."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_columns as prev

HERE = Path(__file__).resolve().parent
HEADING = """218 primitive rules from blank</div>
<h1>When does the rectangle catch up?</h1>
<p>On <code>LLLLLRRRLLL</code> the 136-move rectangle passes from 143,405 onwards.
Three and four periods give later interruptions.
<a href="opposite.html">Inspect the two marks ↗</a></p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LLLLLRRRLLL">Northeast · 136</button>
<button value="LLRLRRLLLLLLRL">Southwest · 260</button>
<button value="LLRLRLLLRLLLLLL">Two waits · 428</button>
<button value="LLRRRLRLRRLLLR">Three interruptions · 726</button>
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
    for name,folder,n in [('short18','Short18',18)]:
        text = (HERE/(name+'-verified.csv')).read_text()
        data = text.splitlines(keepends=True)
        if data[0] != rows[0] or len(data)!=n+1:
            raise ValueError(name)
        rows[198:198] = data[1:]
        for row in csv.DictReader(StringIO(text)):
            w = row['rule']
            if not re.fullmatch('[LR]+',w):
                raise ValueError(w)
            code = (HERE/folder/(w+'.lean')).read_text()
            sections.append(f'<details id="src-{w}"><summary>{w}</summary>'
                            f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    data = ''.join(rows)
    records = list(csv.DictReader(StringIO(data)))
    if (len(records)!=218 or len({r['rule'] for r in records})!=218 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in records) or
            [sum(int(r[k]) for r in records) for k in ('period','box_runs','run_bound','delay')]
            != [166936,3749,3854,54974]):
        raise ValueError('Short18 totals')
    put(old,data)
    put(prev.HEADING,HEADING)
    put('Filter the 200 rules','Filter the 218 rules')
    put("j<197?'Short16':j<199?'WrapCases'", "j<197?'Short16':j<215?'Short18':j<217?'WrapCases'")
    put("['All 200',()=>true]", """['All 218',()=>true],['New 18',(_,i)=>i>=197&&i<215],
 ['First 9 of 18',(_,i)=>i>=197&&i<206],['Next 9 of 18',(_,i)=>i>=206&&i<215],
 ['Position to box > period',r=>r.rectangle-r.position>r.period],
 ['Two short waits',r=>r.rectangle-r.position>r.period&&r.clock-r.position<=r.period&&r.delay<=r.period]""")
    put("['Short sample',(_,i)=>i<197]", "['Short sample',(_,i)=>i<215]")
    put('New 16','Previous 16')
    put('Of 197 short paths and three targeted cases, 40 pass at the observation onset.',
        'Of 215 short paths and three targeted cases, 45 pass at the observation onset.')
    put(s[s.index('The 197 short paths'):s.index('Lean proves the accounting')],
        """The 215 short paths have 85 changing wraps and sixteen paired slides, all interior.
Two further paths each have a pair at the wrap, so the same slide counts twice.
The 98-move example has neither deduction. Across the 218 paths,
3,854 − 87 − 18 = 3,749 runs. Rectangle times below record the first pass.
The period-726 case can later fail at every lag.
""")
    put('Lean sources for the 100 additions','Lean sources for the 118 additions')
    put('</section></main>', '\n'.join(sections)+'</section></main>')
    return s


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
