"""Propose a divisibility chain for each new walk. Lean checks all shifts."""
import argparse
from generate_short4000 import roster, TARGET
from generate_spatial1600 import proposal
from scan_spatial348 import departures


def files(pilot=False):
    for r in roster(pilot):
        w = r['rule']
        t,p,x,y = map(int,[r[k] for k in ('T','p','dx','dy')])
        cells = [(int(z.real),int(z.imag)) for z in departures(w,t,p,x,y)]
        file,source,profile = proposal(w,t,p,x,y,cells)
        source = source.replace('generate_spatial1600.py','generate_short4000_spatial.py')
        source = source.replace('Short1600.'+w,'Short4000.'+w)
        source = source.replace('Short1600.Spatial.'+w,'Short4000.Sites.'+w)
        source = source.replace('open TurmiteInterop','open AtlasFrontier.Short1600.Spatial\nopen TurmiteInterop')
        yield TARGET/file.name,source,profile


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true')
    for file,text,_ in files(parser.parse_args().pilot):
        if not file.exists() or file.read_text()!=text:
            file.write_text(text)
