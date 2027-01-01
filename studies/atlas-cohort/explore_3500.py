"""Extend the frozen 418-path reader by seven short walks and two length examples."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_3000 as previous

HERE = Path(__file__).resolve().parent


def build(records=None):
    page = previous.build()
    start = page.index('rule,trace,primitive,period,')
    old = page[start:page.index('</script>',start)]
    if records is None:
        records = old
        for file in ['short3500-verified.csv','by-length.csv']:
            top,rest = (HERE/file).read_text().split('\n',1)
            if not old.startswith(top+'\n'):
                raise ValueError(file)
            records += rest
    rows = list(csv.DictReader(StringIO(records)))
    if (not records.startswith(old) or not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',records) or
        len(rows)!=427 or len({r['rule'] for r in rows})!=427 or
        [sum(int(r[k]) for r in rows) for k in ('period','box_runs','run_bound','delay')]
            != [1436576,10910,11107,146325]):
        raise ValueError('Sample427 totals')

    def put(before,after):
        nonlocal page
        if page.count(before)!=1:
            raise ValueError(before[:60])
        page = page.replace(before,after)

    snippets = []
    for j,row in enumerate(rows[418:],418):
        w = row['rule']
        if not re.fullmatch('[LR]+',w):
            raise ValueError(w)
        file = ('Short3500' if j<425 else 'ByLength')+'/'+w+'.lean'
        code = (HERE/file).read_text()
        key = 'theorem evidence' if 'theorem evidence' in code else 'theorem proved'
        part = code[code.index(key):].split('\n\n')[0]
        if len(part)>4096:
            raise ValueError(file)
        snippets.append(f'<details id="src-{w}"><summary>{file}</summary><pre>{html.escape(part)}</pre>'
                        '<a href="#pick">Return to controls ↑</a></details>')
    put(old,records)
    put('418 primitive rules from blank','427 primitive rules from blank')
    put('Filter the 418 rules','Filter the 427 rules')
    put('Include initial waits ↗</a>', 'Initial waits ↗</a> · <a href="loss260.html">Loss of the last cell ↗</a>')
    put('<button value="LLRLRRLRLLLRR">', '''<button value="LLRLRRLLLRLRR">Two corners · 232</button>
<button value="LLLRRRLLRRRLRLRR">Two cells · 22,280</button>
<button value="LRLRLRRLLRLLLRRR">Six cells · 780</button>
<button value="LLRLRRLRLLLRR">''')
    put("const file=j>=416?", "const file=j>=425?'ByLength/'+r.rule+'.lean':j>=418?'Short3500/'+r.rule+'.lean':j>=416?")
    put("['All 418',()=>true],['Through 3M · new 13',","""['All 427',()=>true],['Through 3.5M · new 7',(_,i)=>i>=418&&i<425],
 ['First four',(_,i)=>i>=418&&i<422],['Next three',(_,i)=>i>=422&&i<425],['Length residues',(_,i)=>i>=425],
 ['Through 3M · 13',""")
    put("['Grouped residues',(_,i)=>i>=416]", "['Grouped residues',(_,i)=>i>=416&&i<418]")
    put("['Short sample',(_,i)=>i<396||i===400||i===401||i>=403&&i<416]",
        "['Short sample',(_,i)=>i<396||i===400||i===401||i>=403&&i<416||i>=418&&i<425]")
    put('Of 411 short paths and seven targeted cases, 90 pass at the observation onset.',
        'Of 418 short paths and nine targeted cases, 92 pass at the observation onset.')
    put('Across the 418 paths, the bound totals 10,814. Subtract 168 changing wraps and',
        'Across the 427 paths, the bound totals 11,107. Subtract 173 changing wraps and')
    put('24 paired slides to get 10,622 runs.', '24 paired slides to get 10,910 runs.')
    put('<h2>Proofs for 15 additions</h2>','<h2>Proofs for nine additions</h2>'+
        ''.join(snippets)+'<h2>Previous 15 walks</h2>')
    return page


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.parse_args().output.write_text(build())
