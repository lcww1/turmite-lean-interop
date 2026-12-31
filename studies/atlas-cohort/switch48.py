"""Build the offline reader directly from the two Lean tables and the change log."""
import argparse
import json
from pathlib import Path

from verify_switch40 import fixtures as earlier
from verify_switch48 import fixtures, gap_table


def build():
    _,prior=earlier()
    _,rows=fixtures()
    old=prior[28:]+prior[:28]
    for i,(a,b) in enumerate(zip(old,rows,strict=True)):
        # The agreement concerns the full translated loss set.
        delta=14 if i<3 else 12 if i<17 else 15
        dx=delta if a[0][1]=='E' else -delta
        dy=delta if a[0][0]=='N' else -delta
        if (a[0]!=b[0] or a[3]!=b[3] or bool(a[-1])!=bool(b[-1]) or
            any((a[j]+dx,a[j+1]+dy)!=b[j:j+2] for j in (1,6,8))):
            raise ValueError(('Wrong correspondence',i))
    changes=[(t,c,x,y,*next(iter(departed),(None,None))) for t,c,(x,y),departed in gap_table()]
    if ([rows[i][5] for i in (16,17,30)]!=[50352142,52330140,52332729] or
            [r[0] for r in changes if r[4] is None]!=[51667423,52330092]):
        raise ValueError('Check time labels')
    template=Path(__file__).with_suffix('.html.in').read_text(encoding='utf-8')
    data=json.dumps([rows,old,changes],separators=(',',':'))
    if '<' in data or template.count('@@DATA@@')!=1:
        raise ValueError('Reader template')
    return template.replace('@@DATA@@',data)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.parse_args().output.write_text(build(),encoding='utf-8')
