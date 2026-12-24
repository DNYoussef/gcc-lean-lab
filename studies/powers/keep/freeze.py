"""Freeze input-only pairs and rules. No solver, references or outcomes."""
import csv, hashlib, io, sys
from itertools import product
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
S = tuple(map(F,'47/16 3 49/16 63/16 4 65/16'.split()))
R = tuple(map(F,'29/20 33/20 12/5'.split()))
AXES = tuple(map(F,'-2 -1 -1/2 0 1/2 1 3/2 2 3 4'.split()))
BLOCK = {86,87,88,89,96,97,98,99}


def best(cost):
    scores = list(map(cost,AXES))
    return [i for i,x in enumerate(scores) if x==min(scores)]


def vetoes(s,r):
    clock = best(lambda p: abs(p-s))
    nearest = best(lambda q: abs(q-r))
    leading = best(lambda q: abs((q-r)*(5*r-4*q)))
    def protect(cols):
        return BLOCK.intersection(10*i+j for i in clock for j in cols)
    exact = protect(leading) if s in AXES else set()
    return [set(), exact, protect(leading), protect(nearest), protect(range(10)),
            exact if s in AXES else BLOCK]


def make(header,rows):
    buf = io.StringIO()
    writer = csv.writer(buf,lineterminator='\n')
    writer.writerow(header.split())
    writer.writerows(rows)
    return buf.getvalue().encode('ascii')


def generate():
    rows, veto = [], []
    def labels(keys):
        return ' '.join(map(str,sorted(keys)))
    for i,(s,r,ends) in enumerate(product(S,R,[('1','4/3'),('4/3','1')]),1):
        name = 'K%03d' % i
        rows.append([name,'1/7',s-1,1-r,*ends,'1'])
        for j,keep in enumerate(vetoes(s,r),1):
            veto.append([name,j,s,r,int(s in AXES),labels(keep),labels(BLOCK-keep)])
    return {'Inputs.csv':make('id k m n a b y0',rows),
            'Vetoes.csv':make('id rule s r exact protected dropped',veto)}


def digest(files):
    return ''.join(hashlib.sha256(data).hexdigest()+'  '+name+'\n'
                   for name,data in sorted(files.items())).encode('ascii')


def main():
    if not __debug__ or sys.argv[1:] not in ([],['--freeze']):
        raise ValueError('use no arguments to verify')
    assert best(lambda q:abs(q-F(7,4)))==[6,7], 'lost state ties'
    assert vetoes(F(3),F(33,20))[1:4]==[{87},{87},{86}], 'two rankings'
    assert vetoes(F(47,16),F(12,5))[1:]==[set(),{88},{87},{86,87,88,89},BLOCK], 'clock near miss'
    data = generate()
    assert len(data['Inputs.csv'].splitlines())==37 and len(data['Vetoes.csv'].splitlines())==217
    inputs = {f:(HERE/f).read_bytes() for f in ['freeze.py','Plan.md','Prediction.md']}
    data['Before.sha256'] = digest({**data,**inputs})
    if sys.argv[1:]:
        assert not any((HERE/f).exists() for f in data),'record exists'
        for name,raw in data.items():
            with (HERE/name).open('xb') as f:
                f.write(raw)
    for name,raw in data.items():
        assert raw==(HERE/name).read_bytes(),'changed '+name
    assert data['Before.sha256']!=digest({**inputs,**generate(),'Inputs.csv':b'wrong'}),'wrong equation accepted'
    print('BEFORE_OK 36 trips, 216 veto lists, two rankings and a clock near miss')
    print(data['Before.sha256'].decode('ascii'),end='')


if __name__=='__main__':
    main()
