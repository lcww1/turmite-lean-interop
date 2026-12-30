"""Build the standalone corner comparison and check every illustrated cell."""
import argparse
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CASES = ("LLLLLRRRLLL","LLRLRRLLLLLLRL","LLLRLLRRLLLLRRR")


def read(file):
    with (HERE/file).open() as src:
        for record in csv.DictReader(src):
            if record["rule"] in CASES:
                yield {k:v if k in ("rule","tip") else int(v) for k,v in record.items()}


def data():
    result = []
    runs = list(read("opposite-runs.csv"))
    contacts = list(read("opposite-contacts.csv"))
    with (HERE/"gap-scan.csv").open() as src:
        index = {r["rule"]:r for r in csv.DictReader(src)}
    for w in CASES:
        t,p,dx,dy = (int(index[w][k]) for k in ("T","p","dx","dy"))
        geometry = [r for r in read("opposite-geometry.csv") if r["rule"]==w]
        for m in sorted({r["m"] for r in contacts if r["rule"]==w}):
            rows = [r for r in contacts if (r["rule"],r["m"])==(w,m)]
            cells = [r for r in runs if (r["rule"],r["m"])==(w,m)]
            lo,stop = rows[0]["lo"], rows[-1]["stop"]
            tip = rows[0]["tip"]
            if any(r["depth"] or r["right"] or not r["left"] for r in cells):
                raise ValueError("Unexpected comparison")
            if not cells[0]["first"]<lo or any(r["tip"]!=tip for r in rows):
                raise ValueError("Changed first pass or side")
            for i in range(lo-1,stop+1):
                k,u = divmod(i,p)
                g, = [r for r in geometry if r["lo"]<=u<r["stop"]]
                west = g["west"]+dx*k+min(0,dx*(m-1))
                south = g["south"]+dy*k+min(0,dy*(m-1))
                east = west+g["width"]-1+abs(dx)*(m-1)
                north = south+g["height"]-1+abs(dy)*(m-1)
                actual = {(r["x"],r["y"]):r["left"] for r in cells
                          if r["lo"]<=i-r["first"]<r["stop"]}
                if i in (lo-1,stop):
                    if actual:
                        raise ValueError("Interrupted neighbour")
                    continue
                c, = [r for r in rows if r["lo"]<=i<r["stop"]]
                corner = (east,north) if tip=="NE" else (west,south)
                patch = {(c["west"]+a,c["south"]+b)
                         for a in range(c["width"]) for b in range(c["height"])}
                if (corner!=(c["x"],c["y"]) or set(actual)!=patch or actual[corner]!=c["phase"]
                        or any(not (west<=x<=east and south<=y<=north) for x,y in patch)):
                    raise ValueError((w,m,i,corner,actual))
            result.append(dict(w=w,t=t,p=p,dx=dx,dy=dy,m=m,lo=lo,stop=stop,tip=tip,
                               first=cells[0]["first"],geometry=geometry,cells=cells))
    if [a["stop"]-a["lo"] for a in result]!=[24,24,46,114,84,208]:
        raise ValueError("Changed roster")
    return result


def site_view():
    """Index the compact survey for offline lookup by rule, lag and cell."""
    with (HERE/"gap-scan.csv").open() as src:
        info = {r["rule"]:r for r in csv.DictReader(src)}
    groups = {}
    for kind in ("scan","runs"):
        with (HERE/("opposite-"+kind+".csv")).open() as src:
            for r in csv.DictReader(src):
                w,m = r["rule"], int(r["m"])
                x = info[w]
                if not w or set(w)-set("LR"):
                    raise ValueError(w)
                g = groups.setdefault((w,m), dict(w=w,m=m,t=int(x["T"]),q=int(x["p"])*m,
                    dx=int(x["dx"])*m,dy=int(x["dy"])*m,gaps=[],sites=[]))
                if kind=="scan":
                    g["gaps"].append([int(r["lo"]),int(r["stop"])])
                else:
                    g["first"] = int(r["first"])
                    g["sites"].append([int(r[k]) for k in
                                       ("x","y","left","right","lo","stop","depth")])
    for g in groups.values():
        g["sites"].sort(key=lambda s:(-s[-1],s[0],s[1]))
    if len(groups)!=460 or sum(len(g["sites"]) for g in groups.values())!=29262:
        raise ValueError("Study size")
    raw = json.dumps(list(groups.values()),separators=(",",":"))
    return (HERE/"site_runs.html.in").read_text().replace("@@GROUPS@@",raw)


def build():
    template = (HERE/"opposite.html.in").read_text()
    return template.replace("@@CASES@@",json.dumps(data(),separators=(",",":")))


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--sites",type=Path,help="Also build the site reader at this path")
    args = parser.parse_args()
    args.output.write_text(build())
    if args.sites:
        args.sites.write_text(site_view())
