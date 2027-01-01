"""Explore the length test on all eighteen comparison plans, offline."""
from argparse import ArgumentParser
import json
from math import gcd
from pathlib import Path
from scan_waits import HERE, read, require


def examples():
    plans = list(read('spatial-length18.csv'))
    base = list(read('spatial-cost18.csv'))
    probes = list(read('spatial-length-probes.csv'))
    claims = list(read('comparison-minima.csv'))
    require(len(plans)==len(base)==len(claims)==18 and len(probes)==22,'roster sizes')
    for plan,old,minimum in zip(plans,base,claims):
        word,p,d = plan['rule'],int(plan['period']),int(plan['span'])
        require(old['rule']==minimum['rule']==word and int(minimum['span'])==d and
                int(minimum['period'])==p==int(old['period']),word)
        divs = [n for n in range(1,d) if d%n==0]
        remaining = [n for n in divs if p*n%d==0]
        def top(ds):
            return [n for n in ds if all(k==n or k%n for k in ds)]
        marks = top(remaining)
        require(top(divs)==list(map(int,minimum['unfiltered'].split())) and
                marks==list(map(int,minimum['maximal'].split())) and
                len(marks)==int(minimum['minimum'])==int(plan['comparisons']),word)
        offsets = list(map(int,minimum['offsets'].split()))
        hits = []
        for r in probes:
            if r['rule']!=word:
                continue
            k,u,v = map(int,(r['offset'],r['before'],r['after']))
            require(0<=u<len(word) and 0<=v<len(word) and u!=v and int(r['span'])==d,word)
            hits.append([k,u,v])
        require(sorted(offsets)==sorted(k for k,u,v in hits) and
                sorted(gcd(k,d) for k in offsets)==marks,word)
        yield dict(word=word,p=p,d=d,divs=divs,remaining=remaining,raw=top(divs),
                   marks=marks,tests=sorted(hits),reads=plan['reads'])


def build():
    template = (HERE/'cost.html.in').read_text()
    require(template.count('__EXAMPLES__')==1,'placeholder')
    return template.replace('__EXAMPLES__',json.dumps(list(examples()),separators=(',',':')))


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.parse_args().output.write_text(build())
