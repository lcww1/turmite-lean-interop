"""One offline explorer for all 331 cases in ShortMillion.rows."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_700 as prev

HERE = Path(__file__).resolve().parent
HEADING = """331 primitive rules from blank</div>
<h1>When does a moving rectangle first pass?</h1>
<p>On <code>LLRRRLLRLLLLRRRR</code> positions begin repeating with drift at move 957,417.
Readings follow 127 moves later. The first rectangle takes another 1,087 moves, nearly four reading periods.
<a href="ray-losses.html">See why a corner loses one site or two ↗</a></p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LLRRRLLRLLLLRRRR">127 + 1,087 moves</button>
<button value="LLRLRRLRLLLLLRL">329 + 4,271 moves</button>
<button value="LLLLLLRRLRRRRRLL">Period 18,996</button>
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
    text=(HERE/'short-million-verified.csv').read_text()
    extra=text.splitlines(keepends=True)
    if len(extra)!=21 or lines[0]!=extra[0]:
        raise ValueError('Wrong addition')
    lines[308:308]=extra[1:]
    data=''.join(lines)
    records=list(csv.DictReader(StringIO(data)))
    if (len(records)!=331 or len({r['rule'] for r in records})!=331 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in records) or
            [sum(int(r[k]) for r in records) for k in ('period','box_runs','run_bound','delay')]
            != [381442,6411,6563,99012]):
        raise ValueError('ShortMillion totals')
    sections=[]
    for row in records[307:327]:
        w=row['rule']
        if not re.fullmatch('[LR]+',w):
            raise ValueError(w)
        code=(HERE/'ShortMillion'/(w+'.lean')).read_text()
        code=code[code.index('theorem proved :'):].split('\nend ')[0]
        if len(code)>4096:
            raise ValueError('Check proof excerpt for '+w)
        sections.append(f'<details id="src-{w}"><summary>{w}</summary>'
                        f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    put(old,data)
    put(prev.HEADING,HEADING)
    put('Filter the 311 rules','Filter the 331 rules')
    put("j<307?'Short700':j<309?'WrapCases'", "j<307?'Short700':j<327?'ShortMillion':j<329?'WrapCases'")
    put("['All 311',()=>true],['New 22',","""['All 331',()=>true],['New 20',(_,i)=>i>=307&&i<327],
 ['First 9 of 20',(_,i)=>i>=307&&i<316],['Next 11 of 20',(_,i)=>i>=316&&i<327],
 ['Previous 22',""")
    put("['Short sample',(_,i)=>i<307]", "['Short sample',(_,i)=>i<327]")
    put('Of 307 short paths and four targeted cases, 66 pass at the observation onset.',
        'Of 327 short paths and four targeted cases, 70 pass at the observation onset.')
    put('Across the 311 paths, the bound totals 5,991. Subtract 124 changing wraps and',
        'Across the 331 paths, the bound totals 6,563. Subtract 131 changing wraps and')
    put('21 paired slides to get 5,846 runs.', '21 paired slides to get 6,411 runs.')
    put("const file=j===310?", "const file=j===330?")
    put("if(j<285||j>=307)src.href=", "if(j<307||j>=327)src.href=")
    put('2feb4176956f057fbb480cb00586023c5d1faefd','e4ecd745061a27d77a3e2109c73243dba142e5d0')
    put('<section id="source">','<section id="source"><h2>Proofs for the 20 additions</h2>'
        '<p>Each excerpt uses declarations from its file in <code>studies/atlas-cohort/ShortMillion</code>. '
        'The source archive contains the full inputs. Earlier cases link to GitHub.</p>')
    put('</section></main>', '\n'.join(sections)+'</section></main>')
    return s


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
