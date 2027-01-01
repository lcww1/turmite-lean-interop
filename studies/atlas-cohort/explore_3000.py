"""Extend the frozen 403-path reader by the 13 short walks and two grouped examples."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_2500 as previous

HERE = Path(__file__).resolve().parent


def build(records=None):
    page = previous.build()
    start = page.index('rule,trace,primitive,period,')
    old = page[start:page.index('</script>',start)]
    if records is None:
        records = old
        for file in ['short3000-verified.csv','grouped.csv']:
            top,rest = (HERE/file).read_text().split('\n',1)
            if not old.startswith(top+'\n'):
                raise ValueError(file)
            records += rest
    rows = list(csv.DictReader(StringIO(records)))
    if (not records.startswith(old) or not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',records) or
        len(rows)!=418 or len({r['rule'] for r in rows})!=418 or
        [sum(int(r[k]) for r in rows) for k in ('period','box_runs','run_bound','delay')]
            != [1408148,10622,10814,143311]):
        raise ValueError('Sample418 totals')

    def put(before,after):
        nonlocal page
        if page.count(before)!=1:
            raise ValueError(before[:60])
        page = page.replace(before,after)

    snippets = []
    for j,row in enumerate(rows[403:],403):
        w = row['rule']
        if not re.fullmatch('[LR]+',w):
            raise ValueError(w)
        file = ('Short3000' if j<416 else 'Grouped')+'/'+w+'.lean'
        code = (HERE/file).read_text()
        key = 'theorem evidence' if 'theorem evidence' in code else 'theorem proved'
        part = code[code.index(key):].split('\n\n')[0]
        if len(part)>4096:
            raise ValueError(file)
        snippets.append(f'<details id="src-{w}"><summary>{file}</summary><pre>{html.escape(part)}</pre>'
                        '<a href="#pick">Return to controls ↑</a></details>')
    put(old,records)
    put('403 primitive rules from blank','418 primitive rules from blank')
    put('Filter the 403 rules','Filter the 418 rules')
    put('Compare the ten simultaneous interruptions ↗</a>',
        'Ten interrupted lags ↗</a> · <a href="waits.html">Include initial waits ↗</a>')
    put('<button value="LLRLRLLLLRLRLR">', '''<button value="LLRLRRLRLLLRR">Four corners · 224</button>
<button value="LLRLRLLLLRLRRR">One turn changed · 264</button>
<button value="LRLRLRRLLLRLRRRR">Axial classes · 912</button>
<button value="LLLLRLLLRRLRRLLL">Two-cell test · 22,500</button>
<button value="LLRLRLLLLRLRLR">''')
    put("const file=j===402?", "const file=j>=416?'Grouped/'+r.rule+'.lean':j>=403?'Short3000/'+r.rule+'.lean':j===402?")
    put("['All 403',()=>true],['New 17',","""['All 418',()=>true],['Through 3M · new 13',(_,i)=>i>=403&&i<416],
 ['First seven',(_,i)=>i>=403&&i<410],['Next six',(_,i)=>i>=410&&i<416],['Grouped residues',(_,i)=>i>=416],
 ['Through 2.5M · 17',""")
    put("['Short sample',(_,i)=>i<396||i===400||i===401]",
        "['Short sample',(_,i)=>i<396||i===400||i===401||i>=403&&i<416]")
    put('Of 398 short paths and five targeted cases, 85 pass at the observation onset.',
        'Of 411 short paths and seven targeted cases, 90 pass at the observation onset.')
    put('Across the 403 paths, the bound totals 10,515. Subtract 161 changing wraps and',
        'Across the 418 paths, the bound totals 10,814. Subtract 168 changing wraps and')
    put('24 paired slides to get 10,330 runs.', '24 paired slides to get 10,622 runs.')
    put('<h2>Proofs for the latest 18 walks</h2>','<h2>Proofs for 15 additions</h2>'+
        ''.join(snippets)+'<h2>Previous 18 walks</h2>')
    return page


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.parse_args().output.write_text(build())
