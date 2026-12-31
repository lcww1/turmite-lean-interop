"""Build a self-contained reader from the loss table checked in Lean."""
from pathlib import Path
import argparse
import json
from verify_switch24 import fixtures


def build():
    _,rows=fixtures()
    away=[r for r in rows if r[1:3]!=r[5:7]]
    if [(r[1],r[2],r[4]) for r in away]!=[
            (-246,521,26093838),(443,394,26110581),(446,395,27235247)]:
        raise ValueError('Check the three histories against Losses.remote and Losses.other')
    template=Path(__file__).with_suffix('.html.in').read_text()
    data=json.dumps(rows,separators=(',',':'))
    if '<' in data or template.count('@@DATA@@')!=1:
        raise ValueError('Reader template')
    return template.replace('@@DATA@@',data)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.parse_args().output.write_text(build(),encoding='utf-8')
