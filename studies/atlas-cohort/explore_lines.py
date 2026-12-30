"""Offline path explorer for the short sample and the three selected examples."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_opposite as prev

HERE = Path(__file__).resolve().parent
HEADING = """237 primitive rules from blank</div>
<h1>When does the rectangle catch up?</h1>
<p>On <code>LRLLRRL</code>, the first passing rectangle comes 100 moves after
observations begin translating. At five periods there are two later interruptions.
<a href="drift-lines.html">Follow the two sites ↗</a></p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LRLLRRL">Two interruptions · 168</button>
<button value="LLLLLLLLLLLRL">Ten visits</button>
<button value="LLLLLRRRLLL">Northeast · 136</button>
<button value="LLRLRRLLLLLLRL">Southwest · 260</button>
<button value="LLRRRLRLRRLLLR">Three interruptions · 726</button>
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
    for name,folder,n in [('short19','Short19',19)]:
        text = (HERE/(name+'-verified.csv')).read_text()
        data = text.splitlines(keepends=True)
        if data[0] != rows[0] or len(data)!=n+1:
            raise ValueError(name)
        rows[216:216] = data[1:]
        for row in csv.DictReader(StringIO(text)):
            w = row['rule']
            if not re.fullmatch('[LR]+',w):
                raise ValueError(w)
            code = (HERE/folder/(w+'.lean')).read_text()
            sections.append(f'<details id="src-{w}"><summary>{w}</summary>'
                            f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    data = ''.join(rows)
    records = list(csv.DictReader(StringIO(data)))
    if (len(records)!=237 or len({r['rule'] for r in records})!=237 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in records) or
            [sum(int(r[k]) for r in records) for k in ('period','box_runs','run_bound','delay')]
            != [178714,4064,4177,56421]):
        raise ValueError('Short19 totals')
    put(old,data)
    put(prev.HEADING,HEADING)
    put('Filter the 218 rules','Filter the 237 rules')
    put("j<215?'Short18':j<217?'WrapCases'", "j<215?'Short18':j<234?'Short19':j<236?'WrapCases'")
    put("['All 218',()=>true]", """['All 237',()=>true],['New 19',(_,i)=>i>=215&&i<234],
 ['First 10 of 19',(_,i)=>i>=215&&i<225],['Next 9 of 19',(_,i)=>i>=225&&i<234]""")
    put("['Short sample',(_,i)=>i<215]", "['Short sample',(_,i)=>i<234]")
    put('New 18','Previous 18')
    put('Of 215 short paths and three targeted cases, 45 pass at the observation onset.',
        'Of 234 short paths and three targeted cases, 52 pass at the observation onset.')
    put(s[s.index('The 215 short paths'):s.index('Lean proves the accounting')],
        """The 234 short paths have 93 changing wraps and sixteen paired slides, all interior.
Two further paths each have a pair at the wrap, so the same slide counts twice.
The 98-move example has neither deduction. Across the 237 paths,
4,177 − 95 − 18 = 4,064 runs. Rectangle times below record the first pass.
The period-726 case can later fail at every lag.
""")
    put('Lean sources for the 118 additions','Lean sources for the 137 additions')
    put('</section></main>', '\n'.join(sections)+'</section></main>')
    return s


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
