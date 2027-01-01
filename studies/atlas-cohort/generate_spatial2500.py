"""Propose a divisibility chain for each new walk. Lean checks all shifts."""
import argparse
import csv
from generate_short2500 import HERE, TARGET
from generate_spatial1600 import proposal
from generate_gap220 import WORD
from scan_spatial348 import departures


def selected(pilot=False):
    with (HERE/'next-2500000.csv').open() as stream:
        rows = [r for r in csv.DictReader(stream) if int(r['p']) not in (790488,66742) and
                (r['group']=='first' or (not pilot and r['group']=='next'))]
    if len(rows)!=(7 if pilot else 15):
        raise ValueError('Unexpected selection')
    return rows


def files(pilot=False):
    for r in selected(pilot):
        w = r['rule']
        t,p,x,y = map(int,[r[k] for k in ('T','p','dx','dy')])
        cells = [(int(z.real),int(z.imag)) for z in departures(w,t,p,x,y)]
        file,source,profile = proposal(w,t,p,x,y,cells)
        source = source.replace('generate_spatial1600.py','generate_spatial2500.py')
        source = source.replace('Short1600.'+w,'Short2500.'+w)
        source = source.replace('Short1600.Spatial.'+w,'Short2500.Sites.'+w)
        source = source.replace('open TurmiteInterop','open AtlasFrontier.Short1600.Spatial\nopen TurmiteInterop')
        if w==WORD:
            source = source.replace('.proved.classified','.classified')
        yield TARGET/file.name,source,profile


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true')
    for file,text,_ in files(parser.parse_args().pilot):
        if not file.exists() or file.read_text()!=text:
            file.write_text(text)
