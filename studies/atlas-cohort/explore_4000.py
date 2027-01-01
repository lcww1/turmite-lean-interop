"""Extend the frozen 427-path reader by eight short walks and two length examples."""
import argparse
import csv
import html
from io import StringIO
from pathlib import Path
import re

import explore_3500 as previous

HERE = Path(__file__).resolve().parent


def build(records=None):
    page = previous.build()
    start = page.index('rule,trace,primitive,period,')
    old = page[start:page.index('</script>',start)]
    if records is None:
        records = old
        for file in ['short4000-verified.csv','next-length.csv']:
            top,rest = (HERE/file).read_text().split('\n',1)
            if not old.startswith(top+'\n'):
                raise ValueError(file)
            records += rest
    rows = list(csv.DictReader(StringIO(records)))
    if (not records.startswith(old) or not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',records) or
        len(rows)!=437 or len({r['rule'] for r in rows})!=437 or
        [sum(int(r[k]) for r in rows) for k in ('period','box_runs','run_bound','delay')]
            != [1446726,11103,11305,147133]):
        raise ValueError('Sample437 totals')

    def put(before,after):
        nonlocal page
        if page.count(before)!=1:
            raise ValueError(before[:60])
        page = page.replace(before,after)

    snippets = []
    for j,row in enumerate(rows[427:],427):
        w = row['rule']
        if not re.fullmatch('[LR]+',w):
            raise ValueError(w)
        file = ('Short4000' if j<435 else 'NextLength')+'/'+w+'.lean'
        code = (HERE/file).read_text()
        key = 'theorem evidence' if 'theorem evidence' in code else 'theorem proved'
        part = code[code.index(key):].split('\n\n')[0]
        if len(part)>4096:
            raise ValueError(file)
        snippets.append(f'<details id="src-{w}"><summary>{file}</summary><pre>{html.escape(part)}</pre>'
                        '<a href="#pick">Return to controls ↑</a></details>')
    put(old,records)
    put('427 primitive rules from blank','437 primitive rules from blank')
    put('Filter the 427 rules','Filter the 437 rules')
    put('Loss of the last cell ↗</a>', '260 losses ↗</a> · <a href="covers.html">1,662 losses ↗</a>')
    put('<button value="LLRLRRLLLRLRR">', '''<button value="LLRRRLRLRLLRLRLL">Two gaps · 1,962</button>
<button value="LLRRLLRRRLRLL">Three paired slides · 386</button>
<button value="LLRRLRRRLRLLL">Six cells · 2,632</button>
<button value="LRLRLRRRRLLRLRL">Five cells · 1,168</button>
<button value="LLRLRRLLLRLRR">''')
    put("const file=j>=425?", "const file=j>=435?'NextLength/'+r.rule+'.lean':j>=427?'Short4000/'+r.rule+'.lean':j>=425?")
    put("['All 427',()=>true],['Through 3.5M · new 7',",'''['All 437',()=>true],['Through 4M · new 8',(_,i)=>i>=427&&i<435],
 ['First through 3.75M',(_,i)=>i>=427&&i<430],['Next through 4M',(_,i)=>i>=430&&i<435],
 ['More length residues',(_,i)=>i>=435],['Through 3.5M · 7',''')
    put("['Length residues',(_,i)=>i>=425]", "['Length residues',(_,i)=>i>=425&&i<427]")
    put("||i>=418&&i<425]", "||i>=418&&i<425||i>=427&&i<435]")
    put('Of 418 short paths and nine targeted cases, 92 pass at the observation onset.',
        'Of 426 short paths and eleven targeted cases, 92 pass at the observation onset.')
    put('Across the 427 paths, the bound totals 11,107. Subtract 173 changing wraps and',
        'Across the 437 paths, the bound totals 11,305. Subtract 175 changing wraps and')
    put('24 paired slides to get 10,910 runs.', '27 paired slides to get 11,103 runs.')
    put('<h2>Proofs for nine additions</h2>','<h2>Proofs for ten additions</h2>'+
        ''.join(snippets)+'<h2>Previous nine walks</h2>')
    return page


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.parse_args().output.write_text(build())
