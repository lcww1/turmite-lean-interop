"""Render the interval and corner viewer from two Lean exports."""
import argparse
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def build():
    def read(file, keys):
        with (HERE/('return60-'+file+'.csv')).open() as stream:
            for row in csv.DictReader(stream):
                yield row.get('kind'), [int(row[key] or 0) for key in keys.split()]
    bands = [b for _,b in read('bands','first_multiplier last_multiplier failed_from failed_until')]
    edges, marks = [], []
    for kind,v in read('geometry','x y width height from_offset until_offset multiplier'):
        if kind == 'edges':
            edges.append(v[:6])
        elif kind == 'mark':
            marks.append(v[:2]+v[4:])
        else:
            raise ValueError(kind)
    if (len(marks),len(edges),len(bands)) != (9,5,18):
        raise ValueError('Changed interval data')
    gaps = {(lo,a,b) for lo,hi,a,b in bands if a and hi==lo}
    if gaps != {(m,a,b) for x,y,a,b,m in marks}:
        raise ValueError('The marked cells must cover every interruption')
    for x,y,a,b,m in marks:
        if m!=y-x+97 or a!=98*(x-57)+31 or b-a!=42:
            raise ValueError((x,y))
    template = (HERE/'return60.html.in').read_text()
    if template.count('RETURN_DATA') != 1:
        raise ValueError('Missing template slot')
    return template.replace('RETURN_DATA',json.dumps(dict(bands=bands,marks=marks,edges=edges)))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
