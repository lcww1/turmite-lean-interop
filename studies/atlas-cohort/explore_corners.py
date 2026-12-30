"""Offline path explorer for the short sample and the three selected examples."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_returns as prev

HERE = Path(__file__).resolve().parent
HEADING = """184 primitive rules from blank</div>
<h1>What the rectangle sees</h1>
<p>Follow one period of <code>LLLLLRLLLRLRLLR</code> from the first repeating observation.
At longer lags the rectangle can fail after succeeding. <a href="marked196.html">Inspect the corner at every interruption ↗</a></p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LLLLLRLLLRLRLLR">Shared corner · 196</button>
<button value="LLRRLRLRRLL">Period 46 · shorter word</button>
<button value="LLRRLRLRRLLR">Period 46 · extra R</button>
<button value="LLRRRLRRRLRLLLL">Wait · 8,418 moves</button>
<button value="LLLLLLRRLRRR">Nine interruptions</button></nav>"""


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
    for name,folder,n in [('short30','Short30',30)]:
        text = (HERE/(name+'-verified.csv')).read_text()
        data = text.splitlines(keepends=True)
        if data[0] != rows[0] or len(data)!=n+1:
            raise ValueError(name)
        rows[152:152] = data[1:]
        for row in csv.DictReader(StringIO(text)):
            w = row['rule']
            if not re.fullmatch('[LR]+',w):
                raise ValueError(w)
            code = (HERE/folder/(w+'.lean')).read_text()
            sections.append(f'<details id="src-{w}"><summary>{w}</summary>'
                            f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    data = ''.join(rows)
    records = list(csv.DictReader(StringIO(data)))
    if (len(records)!=184 or len({r['rule'] for r in records})!=184 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in records) or
            [sum(int(r[k]) for r in records) for k in ('period','box_runs','run_bound','delay')]
            != [136660,3182,3268,50157]):
        raise ValueError('Short30 totals')
    put(old,data)
    put(prev.HEADING,HEADING)
    put('Filter the 154 rules','Filter the 184 rules')
    put("j<151?'Short25':j<153?'WrapCases'", "j<151?'Short25':j<181?'Short30':j<183?'WrapCases'")
    put("['All 154',()=>true]", """['All 184',()=>true],['New 30',(_,i)=>i>=151&&i<181],
 ['First 11 of 30',(_,i)=>i>=151&&i<162],['Next 19 of 30',(_,i)=>i>=162&&i<181]""")
    put("['Short sample',(_,i)=>i<151]", "['Short sample',(_,i)=>i<181]")
    put('New 25','Previous 25')
    put('Of 151 short paths and three targeted cases, 31 pass at the observation onset.',
        'Of 181 short paths and three targeted cases, 37 pass at the observation onset.')
    put(s[s.index('The 151 short paths'):s.index('Lean proves the accounting')],
        """The 181 short paths have 70 changing wraps and twelve paired slides, all interior.
Two further paths each have a pair at the wrap, so the same slide counts twice.
The 98-move example has neither deduction. Across the 184 paths,
3,268 − 72 − 14 = 3,182 runs.
""")
    put('Lean sources for the 54 additions','Lean sources for the 84 additions')
    put('</section></main>', '\n'.join(sections)+'</section></main>')
    return s


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
