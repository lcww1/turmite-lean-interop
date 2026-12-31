"""Compute spatial periods from the 348 blank trajectories, independently of Lean.

Writes a CSV to stdout. Supply --atlas with a pinned Atlas data directory
to check undirected edge periods against the independent geometry catalogue.
"""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from math import gcd
from pathlib import Path
import sys

from verify_short30 import records


def sample():
    result = []
    for n in (62,38,26,25,30,16,18,19,350,508,700,'-million',1300):
        result += records(f'short{n}-verified.csv')
    for name in ('wrap-cases','return60','gap328'):
        result += records(name+'-verified.csv')
    if len(result)!=348 or len({r['rule'] for r in result})!=348:
        raise ValueError('Wrong sample')
    return result


def departures(word,t,p,u,v):
    """Simulate the literal word, with north as initial heading."""
    z,d = 0j,1j
    board = {}
    path = []
    for i in range(t+p):
        if i>=t:
            path.append(z)
        a = board.get(z,0)
        board[z] = (a+1)%len(word)
        d *= 1j if word[a]=='L' else -1j
        z += d
    if z!=path[0]+complex(u,v):
        raise ValueError('Wrong displacement for '+word)
    return path


def classify(row):
    word = row['rule']
    t,p,u,v = [int(row[k]) for k in ('clock','period','dx','dy')]
    path = departures(word,t,p,u,v)
    drift = complex(u,v)
    full = gcd(u,v)
    step = drift/full

    def key(z):
        # For negative drift, floor division can choose a different representative
        # from Lean. Two cells still have the same key exactly when they differ
        # by an integer multiple of the full displacement.
        q = int(z.real)//u if u else int(z.imag)//v
        return z-q*drift

    def least(marks):
        # The full shift acts as the identity. The least positive shift divides it.
        for n in range(1,full+1):
            if full%n:
                continue
            if all(marks.get(key(k+n*step))==a for k,a in marks.items()):
                return n
        raise ValueError('Lost the full period')

    counts = Counter(map(key,path))
    if min(counts.values())!=int(row['min_visits']):
        raise ValueError('Wrong minimum for '+word)
    # Encode each undirected edge once, at its western or southern endpoint.
    edges = {}
    for z,q in zip(path,path[1:]+[path[0]+drift]):
        base = key(min((z,q),key=lambda a:(a.real,a.imag)))
        edges[base] = edges.get(base,0) | (1 if z.imag==q.imag else 2)

    def phases(m):
        return tuple(i for i in range(len(word))
                     if all(word[j%len(word)]==word[(j+i)%len(word)] for j in range(m)))
    # All words contain both turns. A class with one or more departures
    # always has fewer choices than an absent class.
    if set(word)!={'L','R'} or row['primitive']!='1':
        raise ValueError('Unexpected word '+word)
    palette = {k:phases(m) for k,m in counts.items()}
    forced = {k:True for k,a in palette.items() if a==(0,)}
    result = dict(rule=word,period=p,ordered=full,edges=least(edges),
                  positions=least(dict.fromkeys(counts,True)),forced=least(forced),
                  phases=least(palette),multiplicity=least(counts),
                  classes=len(counts),nforced=len(forced))
    for lower,upper in [('forced','phases'),('phases','multiplicity'),('multiplicity','ordered'),
                        ('positions','phases'),('positions','edges'),('edges','ordered')]:
        if result[upper]%result[lower]:
            raise ValueError((word,lower,upper))
    return result


def geometry(path):
    def load(name,digest):
        file = path/name
        if sha256(file.read_bytes()).hexdigest()!=digest:
            raise ValueError('Expected Atlas 538579e '+name)
        with file.open() as stream:
            return list(csv.DictReader(stream))
    sizes = {r['shape_id']:gcd(int(r['spatial_repeat_major']),int(r['spatial_repeat_minor']))
             for r in load('shapes.csv','cb1190ec16d3fc16479f222ece2236cf53355066331146e33906445b5bf28c5a')}
    return {r['rule']:sizes[r['shape_id']] for r in
            load('shape-members.csv','1e09a36e081aac06a043df306e53f2031e292cbca500e2386eea799a949b2211')}


def scan(atlas=None):
    rows = list(map(classify,sample()))
    if atlas:
        periods = geometry(atlas)
        if any(row['edges']!=periods[row['rule']] for row in rows):
            raise ValueError('Atlas drawing repeat differs')
    for a,b,smaller,larger in [('ordered','multiplicity',0,17),('multiplicity','phases',0,10),
                               ('phases','forced',0,17),('edges','phases',8,8)]:
        if (sum(r[a]<r[b] for r in rows),sum(r[a]>r[b] for r in rows))!=(smaller,larger):
            raise ValueError(('Unexpected comparison',a,b))
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas',type=Path,help='Atlas 538579e data directory')
    data = scan(parser.parse_args().atlas)
    out = csv.DictWriter(sys.stdout,data[0].keys(),lineterminator='\n')
    out.writeheader()
    out.writerows(data)
