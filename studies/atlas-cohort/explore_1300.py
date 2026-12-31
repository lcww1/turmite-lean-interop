"""One offline explorer for all 348 cases in Short1300.rows."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_million as prev

HERE = Path(__file__).resolve().parent
HEADING = """348 primitive rules from blank</div>
<h1>When does a moving rectangle first pass?</h1>
<p>For <code>LLLRRRLLRRRLRRR</code> just one move separates the first repeating positions and readings.
The rectangle takes another 4,957 moves. For <code>LLLLLRRRRRRRLL</code> it works immediately, even with a period of 28,224.
<a href="switch48.html">Explore a different question about moving corners ↗</a></p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LLLRRRLLRRRLRRR">1 + 4,957 moves</button>
<button value="LLLLLRRRRRRRLL">Period 28,224</button>
<button value="LRLRLRLRRRRRRRLR">Period 27,528</button>
""" + prev.HEADING[prev.HEADING.index('<button'):]


def build():
    s = prev.build().split('<section id="source">')[0]+'<section id="source"></section></main></body></html>'

    def put(old,new):
        nonlocal s
        if s.count(old)!=1:
            raise ValueError(old[:80])
        s=s.replace(old,new)

    start=s.index('rule,trace,primitive,period,')
    old=s[start:s.index('</script>',start)]
    lines=old.splitlines(keepends=True)
    text=(HERE/'short1300-verified.csv').read_text()
    extra=text.splitlines(keepends=True)
    if len(extra)!=18 or lines[0]!=extra[0]:
        raise ValueError('Wrong addition')
    lines[328:328]=extra[1:]
    data=''.join(lines)
    records=list(csv.DictReader(StringIO(data)))
    if (len(records)!=348 or len({r['rule'] for r in records})!=348 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in records) or
            [sum(int(r[k]) for r in records) for k in ('period','box_runs','run_bound','delay')]
            != [452734,7123,7280,109260]):
        raise ValueError('Short1300 totals')
    sections=[]
    for row in records[327:344]:
        w=row['rule']
        if not re.fullmatch('[LR]+',w):
            raise ValueError(w)
        code=(HERE/'Short1300'/(w+'.lean')).read_text()
        code=code[code.index('theorem proved :'):].split('\nend ')[0]
        if len(code)>4096:
            raise ValueError('Check proof excerpt for '+w)
        sections.append(f'<details id="src-{w}"><summary>{w}</summary>'
                        f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    put(old,data)
    put(prev.HEADING,HEADING)
    put('Filter the 331 rules','Filter the 348 rules')
    put("j<327?'ShortMillion':j<329?'WrapCases'", "j<327?'ShortMillion':j<344?'Short1300':j<346?'WrapCases'")
    put("['All 331',()=>true],['New 20',","""['All 348',()=>true],['New 17',(_,i)=>i>=327&&i<344],
 ['First 9 of 17',(_,i)=>i>=327&&i<336],['Next 8 of 17',(_,i)=>i>=336&&i<344],
 ['Previous 20',""")
    put("['Short sample',(_,i)=>i<327]", "['Short sample',(_,i)=>i<344]")
    put('Of 327 short paths and four targeted cases, 70 pass at the observation onset.',
        'Of 344 short paths and four targeted cases, 73 pass at the observation onset.')
    put('Across the 331 paths, the bound totals 6,563. Subtract 131 changing wraps and',
        'Across the 348 paths, the bound totals 7,280. Subtract 136 changing wraps and')
    put('21 paired slides to get 6,411 runs.', '21 paired slides to get 7,123 runs.')
    put("const file=j===330?", "const file=j===347?")
    put("if(j<307||j>=327)src.href=", "if(j<327||j>=344)src.href=")
    put('e4ecd745061a27d77a3e2109c73243dba142e5d0','8ea4150cbf9dc968a7274ee5b9a1c18be2137283')
    put('<section id="source">','<section id="source"><h2>Proofs for the 17 additions</h2>'
        '<p>Each excerpt uses declarations from its file in <code>studies/atlas-cohort/Short1300</code>. '
        'The source archive contains the full inputs. Earlier cases link to GitHub.</p>')
    put('</section></main>', '\n'.join(sections)+'</section></main>')
    return s


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
