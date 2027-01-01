"""One offline explorer for all 368 cases in Short1600.rows."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_1300 as prev

HERE = Path(__file__).resolve().parent
HEADING = """368 primitive rules from blank</div>
<h1>When does a moving rectangle first pass?</h1>
<p>For <code>LLRRRLRRRLRLLL</code> readings settle just one move after positions, but the rectangle takes 4,073 more moves.
For <code>LLRLRLLLLRLRLRRL</code> the rectangle works immediately despite a period of 24,444.
<a href="switch56.html">Explore a different question about moving corners ↗</a></p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LLRRRLRRRLRLLL">1 + 4,073 moves</button>
<button value="LLRLRLLLLRLRLRRL">Period 24,444</button>
<button value="LLRRRLLL">244 more moves</button>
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
    text=(HERE/'short1600-verified.csv').read_text()
    extra=text.splitlines(keepends=True)
    if len(extra)!=21 or lines[0]!=extra[0]:
        raise ValueError('Wrong addition')
    lines[345:345]=extra[1:]
    data=''.join(lines)
    records=list(csv.DictReader(StringIO(data)))
    if (len(records)!=368 or len({r['rule'] for r in records})!=368 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in records) or
            [sum(int(r[k]) for r in records) for k in ('period','box_runs','run_bound','delay')]
            != [496334,7736,7904,117925]):
        raise ValueError('Short1600 totals')
    sections=[]
    for row in records[344:364]:
        w=row['rule']
        if not re.fullmatch('[LR]+',w):
            raise ValueError(w)
        code=(HERE/'Short1600'/(w+'.lean')).read_text()
        code=code[code.index('theorem proved :'):].split('\nend ')[0]
        if len(code)>4096:
            raise ValueError('Check proof excerpt for '+w)
        sections.append(f'<details id="src-{w}"><summary>{w}</summary>'
                        f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    put(old,data)
    put(prev.HEADING,HEADING)
    put('Filter the 348 rules','Filter the 368 rules')
    put("j<344?'Short1300':j<346?'WrapCases'", "j<344?'Short1300':j<364?'Short1600':j<366?'WrapCases'")
    put("['All 348',()=>true],['New 17',","""['All 368',()=>true],['New 20',(_,i)=>i>=344&&i<364],
 ['First 10 of 20',(_,i)=>i>=344&&i<354],['Next 10 of 20',(_,i)=>i>=354&&i<364],
 ['Previous 17',""")
    put("['Short sample',(_,i)=>i<344]", "['Short sample',(_,i)=>i<364]")
    put('Of 344 short paths and four targeted cases, 73 pass at the observation onset.',
        'Of 364 short paths and four targeted cases, 78 pass at the observation onset.')
    put('Across the 348 paths, the bound totals 7,280. Subtract 136 changing wraps and',
        'Across the 368 paths, the bound totals 7,904. Subtract 145 changing wraps and')
    put('21 paired slides to get 7,123 runs.', '23 paired slides to get 7,736 runs.')
    put("const file=j===347?", "const file=j===367?")
    put("if(j<327||j>=344)src.href=", "if(j<344||j>=364)src.href=")
    put('8ea4150cbf9dc968a7274ee5b9a1c18be2137283','6d97ee1a2ff46b8a24d24a8afa71a147406fdd1e')
    put('<section id="source">','<section id="source"><h2>Proofs for the 20 additions</h2>'
        '<p>Each excerpt uses declarations from its file in <code>studies/atlas-cohort/Short1600</code>. '
        'The source archive contains the full inputs. Earlier cases link to GitHub.</p>')
    put('</section></main>', '\n'.join(sections)+'</section></main>')
    return s


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
