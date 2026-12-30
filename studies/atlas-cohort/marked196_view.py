"""Generate the offline corner viewer from Lean exports and a numerical overlay."""
import argparse
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def build():
    def read(name):
        with (HERE/('marked196-'+name+'.csv')).open() as stream:
            return list(csv.reader(stream))[1:]

    def numbers(row):
        return [int(x or 0) for x in row]

    bands = list(map(numbers,read('bands')))
    contacts = list(map(numbers,read('contacts')))
    cells = list(map(numbers,read('cells')))
    marks, edges = [], []
    for kind,*values in read('geometry'):
        if kind == 'edges':
            edges.append(numbers(values))
        elif kind == 'mark':
            marks.append(numbers(values[:2]))
        else:
            raise ValueError(kind)
    expected = {(lo,i) for lo,hi,a,b in bands if a and lo==hi for i in range(a,b)}
    actual = set()
    for m,a,b,x,y,c in contacts:
        if [x,y,c] not in cells:
            raise ValueError('Wrong phase on overlay')
        for i in range(a,b):
            k,r = divmod(i,196)
            (l,s,w,_,_,_), = [e for e in edges if e[4]<=r<e[5]]
            if (x,y)!=(l+w-1+2*(k+m-1),s+2*k) or (m,i) in actual:
                raise ValueError('Changed profile')
            actual.add((m,i))
    if (actual!=expected or len(actual)!=346 or
            tuple(map(len,(bands,contacts,marks,edges,cells)))!=(7,7,3,9,45)):
        raise ValueError('Changed proof tables')
    data = dict(bands=bands,contacts=contacts,cells=cells,marks=marks,edges=edges)
    template = (HERE/'marked196.html.in').read_text()
    if template.count('CORNER_DATA')!=1:
        raise ValueError('Missing template slot')
    return template.replace('CORNER_DATA',json.dumps(data))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    parser.parse_args().output.write_text(build())
