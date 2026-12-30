"""Offline path explorer for the short sample and the three selected examples."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_more as prev

HERE = Path(__file__).resolve().parent
HEADING = """154 primitive rules from blank</div>
<h1>Where the rectangle changes</h1>
<p>Step through the 98 departures of <code>LLLLLLRRLRRR</code>. Its first rectangle works 73
moves after observations begin to repeat. <a href="return60.html">See what happens at longer lags</a>
or compare the edges with a paired change on another path.</p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LLLLLLRRLRRR">Nine gaps at longer lags</button>
<button value="LLRRRLLRLLLLR">Pair · 4</button>
<button value="LLRRLLLRLRR">Joint wrap · 61</button>
<button value="LRRRRLRRRLLRRR">Joint wrap · 239</button>
<button value="LLRRRLRLLRLLLR">Wait · 6,425 moves</button></nav>"""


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
    for name,folder,n in [('short25','Short25',25),('return60','GapReturn60',1)]:
        text = (HERE/(name+'-verified.csv')).read_text()
        data = text.splitlines(keepends=True)
        if data[0] != rows[0] or len(data)!=n+1:
            raise ValueError(name)
        if n==25:
            rows[127:127] = data[1:]
        else:
            rows.extend(data[1:])
        for row in csv.DictReader(StringIO(text)):
            w = row['rule']
            if not re.fullmatch('[LR]+',w):
                raise ValueError(w)
            code = (HERE/folder/(w+'.lean')).read_text()
            sections.append(f'<details id="src-{w}"><summary>{w}</summary>'
                            f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    data = ''.join(rows)
    records = list(csv.DictReader(StringIO(data)))
    if (len(records)!=154 or len({r['rule'] for r in records})!=154 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in records) or
            [sum(int(r[k]) for r in records) for k in ('period','box_runs','run_bound','delay')]
            != [93492,2603,2674,37110]):
        raise ValueError('Sample154 totals')
    put(old,data)
    put(prev.HEADER,HEADING)
    put('Filter the 128 rules','Filter the 154 rules')
    put("j<126?'Short26':'WrapCases'", "j<126?'Short26':j<151?'Short25':j<153?'WrapCases':'GapReturn60'")
    put("['All 128',()=>true]", """['All 154',()=>true],['New 25',(_,i)=>i>=126&&i<151],
 ['First 10 of 25',(_,i)=>i>=126&&i<136],['Next 15 of 25',(_,i)=>i>=136&&i<151]""")
    put("['Short sample',(_,i)=>i<126]", "['Short sample',(_,i)=>i<151]")
    put('New 26','Previous 26')
    put('Of 126 short paths and two selected joint wraps, 28 pass at the observation onset.',
        'Of 151 short paths and three targeted cases, 31 pass at the observation onset.')
    put(s[s.index('The 126 short paths'):s.index('Lean proves the accounting')],
        '''The 151 short paths have 57 changing wraps and ten paired slides, all interior.
Two further paths each have a pair at the wrap, so the same slide counts twice.
The 98-move example has neither deduction. Across the 154 paths,
2,674 − 59 − 12 = 2,603 runs.
''')
    put('Lean sources for the 28 additions','Lean sources for the 54 additions')
    put('The two joint cases also import their blank replays.',
        'The longer cases use separate blank replays. The archive includes the proofs of the gap schedules.')
    put('</section></main>', '\n'.join(sections)+'</section></main>')
    return s


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
