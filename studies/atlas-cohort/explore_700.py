"""One offline explorer for all 311 cases in Short700.rows."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_508 as prev

HERE = Path(__file__).resolve().parent
HEADING = """311 primitive rules from blank</div>
<h1>How long after positions do readings repeat?</h1>
<p>On <code>LRLRLRLRRRRRRLLR</code>, observations settle three moves after positions.
The first passing rectangle then takes 6,491 more moves. Compare the two waits below.
<a href="joint-losses.html">See two northwest sites lost on one move ↗</a></p>
<nav id="examples" aria-label="Compare verified cases">
<button value="LRLRLRLRRRRRRLLR">3 + 6,491 moves</button>
<button value="LLRLRLLLRLRLRR">222 + 628 moves</button>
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
    text=(HERE/'short700-verified.csv').read_text()
    extra=text.splitlines(keepends=True)
    if len(extra)!=23 or lines[0]!=extra[0]:
        raise ValueError('Wrong addition')
    lines[286:286]=extra[1:]
    data=''.join(lines)
    records=list(csv.DictReader(StringIO(data)))
    if (len(records)!=311 or len({r['rule'] for r in records})!=311 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',data) or
            any(r['primitive']!='1' or r['outcome']!='flexible' for r in records) or
            [sum(int(r[k]) for r in records) for k in ('period','box_runs','run_bound','delay')]
            != [338302,5846,5991,83856]):
        raise ValueError('Short700 totals')
    sections=[]
    for row in records[285:307]:
        w=row['rule']
        if not re.fullmatch('[LR]+',w):
            raise ValueError(w)
        code=(HERE/'Short700'/(w+'.lean')).read_text()
        code=code[code.index('theorem proved :'):].split('\nend ')[0]
        if len(code)>4096:
            raise ValueError('Check proof excerpt for '+w)
        sections.append(f'<details id="src-{w}"><summary>{w}</summary>'
                        f'<pre>{html.escape(code)}</pre><a href="#pick">Return to controls ↑</a></details>')
    put(old,data)
    put(prev.HEADING,HEADING)
    put('Filter the 289 rules','Filter the 311 rules')
    put("j<285?'Short508':j<287?'WrapCases'", "j<285?'Short508':j<307?'Short700':j<309?'WrapCases'")
    put("['All 289',()=>true],['New 25',","""['All 311',()=>true],['New 22',(_,i)=>i>=285&&i<307],
 ['First 13 of 22',(_,i)=>i>=285&&i<298],['Next 9 of 22',(_,i)=>i>=298&&i<307],
 ['Previous 25',""")
    put("['Short sample',(_,i)=>i<285]", "['Short sample',(_,i)=>i<307]")
    put('Of 285 short paths and four targeted cases, 64 pass at the observation onset.',
        'Of 307 short paths and four targeted cases, 66 pass at the observation onset.')
    put('Across the 289 paths, the bound totals 5,169. Subtract 114 changing wraps and',
        'Across the 311 paths, the bound totals 5,991. Subtract 124 changing wraps and')
    put('21 paired slides to get 5,034 runs.', '21 paired slides to get 5,846 runs.')
    put("const file=j===288?", "const file=j===310?")
    put("if(j<260||j>=285)src.href=", "if(j<285||j>=307)src.href=")
    put('7f10454cf472902373eca4368fd842b17dacab5b','2feb4176956f057fbb480cb00586023c5d1faefd')
    put('<section id="source">','<section id="source"><h2>Proofs for the 22 additions</h2>'
        '<p>Each excerpt uses declarations from its file in <code>studies/atlas-cohort/Short700</code>. '
        'The source archive contains the full inputs. Earlier cases link to GitHub.</p>')
    put('</section></main>', '\n'.join(sections)+'</section></main>')
    return s


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
