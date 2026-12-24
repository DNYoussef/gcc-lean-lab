"""Freeze input-only predictions before examining numerical scores."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha256
import csv
import io
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'Clock choices'))
import clocks

FILES = ['Plan.md', 'forecast.py', '../Clock choices/clocks.py',
         '../Second reference/bounds.py']
FILES += ['../Unseen coefficients/' + p for p in
          ('recipe.py', 'audit.py', 'score.py', 'replay.py', 'solve.py')]


def data():
    grid = product(map(F, ('-2','-1','1','3/2','3','4')),
                   map(F, ('-9/10','3/5','13/10','19/10')),
                   ('1/6','1/3'), (('1','4/3'), ('4/3','1')))
    buffer = io.StringIO()
    out = csv.writer(buffer, lineterminator='\n')
    out.writerow('id k m n a b y0'.split())
    for i,(s,r,k,(a,b)) in enumerate(grid,1):
        out.writerow((f'V{i:03d}',k,s-1,1-r,a,b,1))
    raw = buffer.getvalue()
    rows = list(csv.DictReader(io.StringIO(raw)))
    preds = {r['id']: clocks.predict(r) for r in rows}
    if len(preds) != 96 or len(set(tuple(r.values())[1:] for r in rows)) != 96:
        raise ValueError('input grid')
    return rows, preds, raw.encode('ascii')


def check(write=False):
    rows, preds, raw = data()
    best = (json.dumps(preds, sort_keys=True) + '\n').encode('ascii')
    outputs = {'Inputs.csv': raw, 'Predictions.json': best}
    entries = [(p, (HERE/p).read_bytes()) for p in FILES] + list(outputs.items())
    pins = ''.join(sha256(b).hexdigest() + '  ' + p + '\n' for p,b in entries)
    outputs['Frozen.txt'] = pins.encode('ascii')
    if write and any((HERE/p).exists() for p in outputs):
        raise FileExistsError('existing records')
    for p,b in outputs.items():
        if write:
            with (HERE/p).open('xb') as out:
                out.write(b)
        if (HERE/p).read_bytes() != b:
            raise ValueError('mismatch ' + p)
    return rows, preds


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--freeze']):
        raise ValueError('usage: forecast.py [--freeze]')
    rows,preds = check(bool(sys.argv[1:]))
    for arm in ('baseline','extension'):
        print(arm, sum(p[arm]['status']=='ok' for p in preds.values()),
              sum(len(p[arm]['candidates']) for p in preds.values()))
    print('PREDICTIONS_FIXED',len(rows),sha256((HERE/'Frozen.txt').read_bytes()).hexdigest())
