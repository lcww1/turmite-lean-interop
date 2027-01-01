"""One offline explorer for all 385 cases in Short2000.rows."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_1600 as prev

HERE = Path(__file__).resolve().parent
HEADING = """385 primitive rules from blank</div>
<h1>When does a moving rectangle first pass?</h1>
<p>For <code>LLLRLRRLRRLLRL</code> the readings settle one move after positions. The rectangle takes another 1,135 moves.
For <code>LRLRRRRLRLLRRLR</code> positions settle 142 moves before readings, but the rectangle works as soon as readings settle.
<a href="five.html">See how five longer tests can fail together ↗</a></p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LLLRLRRLRRLLRL">1 + 1,135 moves</button>
<button value="LRLRRRRLRLLRRLR">142 + 0 moves</button>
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
    text=(HERE/'short2000-verified.csv').read_text()
    extra=text.splitlines(keepends=True)
    if len(extra)!=18 or lines[0]!=extra[0]:
        raise ValueError('Wrong addition')
    lines[365:365]=extra[1:]
    data=''.join(lines)
    records=list(csv.DictReader(StringIO(data)))
    if (len(records)!=385 or len({r['rule'] for r in records})!=385 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in records) or
            [sum(int(r[k]) for r in records) for k in ('period','box_runs','run_bound','delay')]
            != [507464,8040,8217,123305]):
        raise ValueError('Short2000 totals')
    sections=[]
    for row in records[364:381]:
        w=row['rule']
        if not re.fullmatch('[LR]+',w):
            raise ValueError(w)
        code=(HERE/'Short2000'/(w+'.lean')).read_text()
        code=code[code.index('theorem proved :'):].split('\nend ')[0]
        if len(code)>4096:
            raise ValueError('Check proof excerpt for '+w)
        sections.append(f'<details id="src-{w}"><summary>{w}</summary>'
                        f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    put(old,data)
    put(prev.HEADING,HEADING)
    put('Filter the 368 rules','Filter the 385 rules')
    put("j<364?'Short1600':j<366?'WrapCases'", "j<364?'Short1600':j<381?'Short2000':j<383?'WrapCases'")
    put("['All 368',()=>true],['New 20',","""['All 385',()=>true],['New 17',(_,i)=>i>=364&&i<381],
 ['First 7 of 17',(_,i)=>i>=364&&i<371],['Next 10 of 17',(_,i)=>i>=371&&i<381],
 ['Previous 20',""")
    put("['Short sample',(_,i)=>i<364]", "['Short sample',(_,i)=>i<381]")
    put('Of 364 short paths and four targeted cases, 78 pass at the observation onset.',
        'Of 381 short paths and four targeted cases, 82 pass at the observation onset.')
    put('Across the 368 paths, the bound totals 7,904. Subtract 145 changing wraps and',
        'Across the 385 paths, the bound totals 8,217. Subtract 154 changing wraps and')
    put('23 paired slides to get 7,736 runs.', '23 paired slides to get 8,040 runs.')
    put("const file=j===367?", "const file=j===384?")
    put("if(j<344||j>=364)src.href=", "if(j<364||j>=381)src.href=")
    put('6d97ee1a2ff46b8a24d24a8afa71a147406fdd1e','38860eaff39e8edf5991ffdcbae504a81da94628')
    put('<section id="source">','<section id="source"><h2>Proofs for the 17 additions</h2>'
        '<p>Each excerpt uses declarations from its file in <code>studies/atlas-cohort/Short2000</code>. '
        'The source archive contains the full inputs. Earlier cases link to GitHub.</p>')
    put('</section></main>', '\n'.join(sections)+'</section></main>')
    return s


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
