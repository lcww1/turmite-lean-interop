"""Propose a divisibility chain for each new walk. Lean checks all shifts."""
import argparse
from generate_short3000 import roster, TARGET
from generate_spatial1600 import proposal
from scan_spatial348 import departures


def files(pilot=False):
    for r in roster(pilot):
        w = r['rule']
        t,p,x,y = map(int,[r[k] for k in ('T','p','dx','dy')])
        cells = [(int(z.real),int(z.imag)) for z in departures(w,t,p,x,y)]
        file,source,profile = proposal(w,t,p,x,y,cells)
        source = source.replace('generate_spatial1600.py','generate_short3000_spatial.py')
        source = source.replace('Short1600.'+w,'Short3000.'+w)
        source = source.replace('Short1600.Spatial.'+w,'Short3000.Sites.'+w)
        source = source.replace('open TurmiteInterop','open AtlasFrontier.Short1600.Spatial\nopen TurmiteInterop')
        if x==0:
            if profile!=(1,1,1) or y!=-2:
                raise ValueError('Unexpected axial case')
            source = source.replace('import Short1600.Ladder','import Short3000.Direction')
            source = source[:source.index('theorem profile :')]+f'''theorem stages : Direction.Levels word step 2 1 1 1 := by
  have disp : cycle.v = (0,-2) := rfl
  have cnt : Stable cycle step id 1 :=
    from_table census disp (d:=2) (by decide) (by decide) (by decide +kernel)
  exact Direction.axial cycle rfl rfl rfl (by rw [disp]; unfold Down; decide) cnt

end AtlasFrontier.Short3000.Sites.{w}
'''
        yield TARGET/file.name,source,profile


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true')
    for file,text,_ in files(parser.parse_args().pilot):
        if not file.exists() or file.read_text()!=text:
            file.write_text(text)
