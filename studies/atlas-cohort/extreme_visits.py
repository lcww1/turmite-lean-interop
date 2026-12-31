"""Build the offline two-passage reader directly from checked Lean literals."""
from pathlib import Path
import argparse
import json
from verify_switch16 import fixtures,losses


def build():
    early,late,front=fixtures()
    def translated(i):
        a,b=early[i],late[i]
        return (a[0]+167,a[1]-39)==b[:2]
    if [i for i in range(30) if translated(i)]!=list(range(1,29)):
        raise ValueError('Position window')
    if [i for i in range(5,21) if early[i][2:]==late[i][2:]]!=list(range(6,20)):
        raise ValueError('Reading window')
    template=Path(__file__).with_suffix('.html.in').read_text()
    data=json.dumps([early,late,front,losses(front)],separators=(',',':'))
    if '<' in data or template.count('@@DATA@@')!=1:
        raise ValueError('Reader template')
    return template.replace('@@DATA@@',data)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build(),encoding='utf-8')
