"""Build a self-contained reader from the loss table checked in Lean."""
from pathlib import Path
import argparse
import json
from verify_switch32 import fixtures


def build():
    _,rows=fixtures()
    if rows[-2:]!=[('NW',-265,542,3,3,34465562,-265,542,-265,543),
                   ('NW',-264,543,2,3,34465562,-265,542,-265,543)]:
        raise ValueError('Check the last two records against Loss32.joint')
    template=Path(__file__).with_suffix('.html.in').read_text()
    data=json.dumps(rows,separators=(',',':'))
    if '<' in data or template.count('@@DATA@@')!=1:
        raise ValueError('Reader template')
    return template.replace('@@DATA@@',data)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.parse_args().output.write_text(build(),encoding='utf-8')
