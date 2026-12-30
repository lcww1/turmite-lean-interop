"""Propose the small two-sided entrance. Checks outside it are part of the premise."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from generate_gap_types import extract

HERE = Path(__file__).resolve().parent
CASE = ("LLLRLLRRLLLLRRR", 62_357_192, 124, 2, -2)


def observe():
    word, t, p, dx, dy = CASE
    with TemporaryDirectory() as d:
        exe = Path(d)/"replay"
        subprocess.run(["c++", "-O3", "-std=c++17", HERE/"replay_frontier.cpp", "-o", exe],
                       check=True)
        raw = subprocess.check_output([exe], input=f"{word} {t}\n".encode())
    head, grid = raw.split(b"\n", 1)
    x, y, h, west, east, south, north = map(int, head.split())
    if len(grid) != (east-west+1)*(north-south+1) or (x,y,h) != (538,302,2):
        raise ValueError("Unexpected endpoint")
    # Include the predecessor row only through x=543. The true mark at
    # (544,303) is outside the infinite region of the proposed entrance.
    field = {}
    for i, c in enumerate(grid):
        if not c:
            continue
        a, b = west+i%(east-west+1), south+i//(east-west+1)
        if a>=537 and (b<=302 or (b==303 and a<=543)):
            if (a>543 or (a==543 and b<283)):
                raise ValueError(("Uncovered mark",a,b,c))
            field[a,b] = c
    if len(field)!=594 or sum(a+b<834 for a,b in field if b<=302)!=576:
        raise ValueError("Changed quadrant")
    pose = x,y,h
    path, after = [], field.copy()
    for _ in range(p):
        if not (537<=x<=543 and 295<=y<=303):
            raise ValueError("Unexpected departure")
        path.append((x,y))
        c = after.get((x,y),0)
        after[x,y] = (c+1)%len(word)
        h = (h+(1 if word[c]=="R" else -1))%4
        x += (0,1,0,-1)[h]
        y += (1,0,-1,0)[h]
    if (x,y,h)!=(pose[0]+dx,pose[1]+dy,pose[2]):
        raise ValueError("Drift")
    return path,field,pose,after,(x,y,h)


def generate():
    data = observe()
    text = extract("Switch", data, CASE)
    def code(field):
        return sum(c << (8*(x-537+7*(y-283))) for (x,y),c in field.items() if y>=283)
    extra = (1<<63)-1
    lines = text.splitlines()
    for i, line in enumerate(lines):
        if line.startswith("def band "):
            lines[i] = line.replace("537,295,7,9","537,283,7,21").replace(
                f"0x{extra:x}", f"0x{extra<<84:x}")
        for name,field in [("start",data[1]),("finish",data[3])]:
            if line.startswith("def "+name+" "):
                lines[i] = line.partition("0x")[0] + f"0x{code(field):x}⟩"
    return ("\n".join(lines)+"\n").replace("generate_gap_types.py","generate_switch.py")


if __name__ == "__main__":
    (HERE/"Opposite/SwitchData.lean").write_text(generate())
