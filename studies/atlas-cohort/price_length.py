"""Use the period length to drop unnecessary residue comparisons."""
from argparse import ArgumentParser
from math import gcd
from pathlib import Path

from optimise_residues import HERE, block, inputs, optimise, render, rows
from verify_short30 import records


def calculate(atlas):
    roster = {r['rule']:r for r in rows(atlas)}
    old = records('spatial-probes18.csv')
    result,table,lines = [],[],[]
    for info in records('spatial-cost18.csv'):
        w = info['rule']
        r = roster[w]
        t,p,u,v = inputs(r)
        d = gcd(u,v)
        if info['reads']:
            cells = block(atlas,r)
            price,probes = optimise(w,cells,u,v,True)
            if len(cells)!=p or price>int(info['proposed']):
                raise ValueError(w)
        else:
            price = ''
            probes = [q for q in old if q['rule']==w and (p*int(q['offset']))%d==0]
        tests = ','.join('⟨{offset},({x},{y}),{before},{after}⟩'.format(**q) for q in probes)
        lines.append(f'  ({p},⟨"{w}",({u//d},{v//d}),{d},[{tests}]⟩)')
        result.append(dict(rule=w,period=p,span=d,original=info['pairs'],comparisons=len(probes),
                           cells=price,reads=2*price))
        table.extend(probes)
    src = (HERE/'Sample418/Length.in').read_text().replace('__TRIALS__',',\n'.join(lines))
    print(len(result),len(table),sum(r['cells'] or 0 for r in result))
    return {'spatial-length18.csv':render(result),'spatial-length-probes.csv':render(table),
            'Sample418/Length.lean':src}


if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--atlas',type=Path,required=True)
    p.add_argument('--write',action='store_true')
    args = p.parse_args()
    for file,text in calculate(args.atlas).items():
        if args.write:
            (HERE/file).write_bytes(text.encode())
        if (HERE/file).read_bytes()!=text.encode():
            raise ValueError(file)
