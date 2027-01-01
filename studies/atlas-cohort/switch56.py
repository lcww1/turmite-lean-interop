"""Build a self-contained reader from the Lean inputs and checked tables."""
import argparse
import json
from pathlib import Path
import re

from verify_switch56 import HERE, contacts, fixtures, trace


def period():
    data=(HERE/'Opposite/SwitchData.lean').read_text()
    packed=int(re.search(r'def start : Packed := ⟨\(538,302\),.south,(0x[0-9a-f]+)⟩',data)[1],16)
    rule='LLLRLLRRLLLLRRR'
    x,y,h=538,302,2
    samples=[]
    for _ in range(124):
        if not (537<=x<=543 and 295<=y<=303):
            raise ValueError('Outside local frame')
        shift=8*(x-537+7*(y-283))
        k=(packed>>shift)&255
        samples.append((x,y,h,k))
        packed+=((k+1)%15-k)<<shift
        h=(h+(-1 if rule[k]=='L' else 1))%4
        x+=(0,1,0,-1)[h]
        y+=(1,0,-1,0)[h]
    if (x,y,h)!=(540,300,2):
        raise ValueError('Wrong period endpoint')
    return samples


def build():
    data=dict(corners=contacts(),losses=fixtures()[1],path=period())
    data['samples'],data['times']=trace()
    text=(HERE/'switch56.html.in').read_text()
    token='@@DATA@@'
    if text.count(token)!=1:
        raise ValueError('Expected one insertion point')
    return text.replace(token,json.dumps(data,separators=(',',':')).replace('<',r'\u003c'))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build(),encoding='utf-8')
