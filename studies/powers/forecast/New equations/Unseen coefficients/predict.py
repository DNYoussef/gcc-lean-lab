"""Build predictions using only the frozen inputs. No outcome files."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import csv, hashlib, io, json, sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from recipe import propose


def rows():
    for i,(p,r,k,y,(a,b)) in enumerate(product(
        map(F,'-1/2 1/2 3/2 2'.split()),
        map(F,'-7/6 -3/4 2/3 7/5 8/5 9/5'.split()),
        map(F,'1/5 2/5'.split()), map(F,'7/8 9/8'.split()),
        [(1,F(3,2)),(F(3,2),1)]),1):
        yield dict(id=f'U{i:03d}',k=str(k),m=str(p-1),n=str(1-r),a=str(a),b=str(b),y0=str(y))


def check(freeze=False):
    cases=list(rows())
    if len(cases)!=192 or len(set(tuple(c.values())[1:] for c in cases))!=192:
        raise ValueError("design count")
    lines=io.StringIO()
    out=csv.DictWriter(lines,list(cases[0]),lineterminator="\n")
    out.writeheader()
    out.writerows(cases)
    preds={c['id']:propose(**{k:v for k,v in c.items() if k!='id'}) for c in cases}
    files={'Inputs.csv':lines.getvalue().encode(),
           'Predictions.json':(json.dumps(preds,sort_keys=True,indent=2)+'\n').encode()}
    named=['Before scores.md','recipe.py','predict.py','audit.py','score.py','replay.py']
    pins={p:hashlib.sha256((HERE/p).read_bytes()).hexdigest() for p in named}
    pins.update({p:hashlib.sha256(b).hexdigest() for p,b in files.items()})
    files['Frozen.txt']=''.join(h+'  '+f+'\n' for f,h in pins.items()).encode()
    for name,data in files.items():
        if freeze:
            with (HERE/name).open('xb') as out:
                out.write(data)
        if (HERE/name).read_bytes()!=data:
            raise ValueError(name)
    print('BEFORE_SCORES_OK',len(cases),pins['Predictions.json'])
    return cases,preds


if __name__=='__main__':
    if sys.argv[1:] not in ([],['--freeze']):
        raise SystemExit('Only --freeze creates inputs.')
    check(bool(sys.argv[1:]))
