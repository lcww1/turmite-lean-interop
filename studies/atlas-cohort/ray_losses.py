"""Build a self-contained reader from the loss table checked in Lean."""
from pathlib import Path
import argparse
import json
from verify_switch40 import fixtures, local_window


def build():
    _,rows=fixtures()
    if rows[0][5]!=44048792 or rows[-1][5]!=44072756:
        raise ValueError('Check first and last landings')
    template=Path(__file__).with_suffix('.html.in').read_text()
    data=json.dumps(rows,separators=(',',':'))
    if '<' in data or template.count('@@DATA@@')!=1:
        raise ValueError('Reader template')
    tile=local_window()
    cells=[]
    for y,row in enumerate(tile):
        for x,v in enumerate(row):
            label={(4,4):'C', (4,3):'D', (5,3):'A', (5,4):'B', (6,3):'E'}.get((x,y),'')
            kind=label if label else ('ink' if v else 'blank')
            title=(label+' · ' if label else '')+f'({x-4}, {4-y})'
            cells.append(f'<span class="{kind}" title="{title}">{v}</span>')
    if template.count('@@TILE@@')!=1:
        raise ValueError('Window template')
    return template.replace('@@DATA@@',data).replace('@@TILE@@',''.join(cells))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.parse_args().output.write_text(build(),encoding='utf-8')
