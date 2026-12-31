"""One offline explorer for all 289 cases in Short508.rows."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_350 as prev

HERE = Path(__file__).resolve().parent
HEADING = """289 primitive rules from blank</div>
<h1>How long after positions do readings repeat?</h1>
<p>On <code>LLRRLRRRLLLRRL</code>, readings take 1,428 more moves.
The first passing rectangle takes another 13. Compare the two waits below.
<a href="corner-losses.html">See a corner displaced from 50 cells away ↗</a></p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LLRRLRRRLLLRRL">1,428 + 13 moves</button>
<button value="LLLLLRLLLLRLLLLL">Minimum of five visits</button>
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
    text=(HERE/'short508-verified.csv').read_text()
    extra=text.splitlines(keepends=True)
    if len(extra)!=26 or lines[0]!=extra[0]:
        raise ValueError('Wrong addition')
    lines[261:261]=extra[1:]
    data=''.join(lines)
    records=list(csv.DictReader(StringIO(data)))
    if (len(records)!=289 or len({r['rule'] for r in records})!=289 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in records) or
            [sum(int(r[k]) for r in records) for k in ('period','box_runs','run_bound','delay')]
            != [279130,5034,5169,66933]):
        raise ValueError('Short508 totals')
    sections=[]
    for row in records[260:285]:
        w=row['rule']
        if not re.fullmatch('[LR]+',w):
            raise ValueError(w)
        code=(HERE/'Short508'/(w+'.lean')).read_text()
        code=code[code.index('theorem proved :'):].split('\nend ')[0]
        if len(code)>4096:
            raise ValueError('Check proof excerpt for '+w)
        sections.append(f'<details id="src-{w}"><summary>{w}</summary>'
                        f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    put(old,data)
    put(prev.HEADING,HEADING)
    put('Filter the 264 rules','Filter the 289 rules')
    put("j<260?'Short350':j<262?'WrapCases'", "j<260?'Short350':j<285?'Short508':j<287?'WrapCases'")
    put("['All 264',()=>true],['New 26',","""['All 289',()=>true],['New 25',(_,i)=>i>=260&&i<285],
 ['First 15 of 25',(_,i)=>i>=260&&i<275],['Next 10 of 25',(_,i)=>i>=275&&i<285],
 ['Previous 26',""")
    put("['Short sample',(_,i)=>i<260]", "['Short sample',(_,i)=>i<285]")
    put('Of 260 short paths and four targeted cases, 58 pass at the observation onset.',
        'Of 285 short paths and four targeted cases, 64 pass at the observation onset.')
    put(s[s.index('The 260 short paths'):s.index('Lean proves the accounting')],
        """Across the 289 paths, the bound totals 5,169. Subtract 114 changing wraps and
21 paired slides to get 5,034 runs. Rectangle times below record the first pass.
The period-726 and period-328 cases can later fail at every lag.
""")
    put("const file=(j<62", "const file=j===288?'Gap328.lean':(j<62")
    put("src.textContent=j===263?'Gap328.lean':file;", "src.textContent=file;")
    put("if(j<234||(j>=260&&j<263))src.href=", "if(j<260||j>=285)src.href=")
    put('1321e526e06674cd2728a975cf56f44e0aee400a','7f10454cf472902373eca4368fd842b17dacab5b')
    put('<section id="source">','<section id="source"><h2>Proofs for the 25 additions</h2>'
        '<p>Each excerpt uses declarations from its file in <code>studies/atlas-cohort/Short508</code>. '
        'The source archive contains the full inputs. Earlier cases link to GitHub.</p>')
    put('</section></main>', '\n'.join(sections)+'</section></main>')
    return s


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
