"""Compute the K panel from the earlier numerical kernels. No search or network."""
from pathlib import Path
from fractions import Fraction as F
from tempfile import TemporaryDirectory
import subprocess
from hashlib import sha256
import csv, gzip, io, math, runpy, sys

HERE = Path(__file__).resolve().parent
START = '175844afb9f8d7d252b689cb43dba8c863d5c619cdf8282a0eca507367e5f426'
SOLVER = '50b9d5b2868f8f76859165a6a46e9285b580311ab32576c7691d9344dc7a75e9'
REF = '11dee099e0e734dfbcb35f722e9aed8e5413b953e3c5cf95ac2c1065ea32f070'


def pin(file, expected):
    if sha256(file.read_bytes()).hexdigest()!=expected:
        raise ValueError('changed '+file.name)


def inputs(powers):
    pin(HERE/'Before.sha256',START)
    for record in (HERE/'Before.sha256').read_text('ascii').splitlines():
        value, name = record.split('  ')
        pin(HERE/name,value)
    code = powers/'grid'
    pin(code/'verify.py',SOLVER)
    pin(HERE/'Endpoints/bounds.py',REF)
    grid = runpy.run_path(str(code/'verify.py'))
    _, solver, _, _ = grid['inputs'](powers)
    with (HERE/'Inputs.csv').open(encoding='ascii',newline='') as stream:
        rows = list(csv.DictReader(stream))
    assert [r['id'] for r in rows]==['K%03d'%i for i in range(1,37)]
    return grid,solver,rows,runpy.run_path(str(HERE/'Endpoints/bounds.py'))


def rank(grid, data, lo, hi):
    assert len(data)==12800 and all(math.isfinite(z) and z>0 for item in data for z in item[:2])
    pairs = [(x.as_integer_ratio(),y.as_integer_ratio()) for x,y,*rest in data]
    unit = max(b for pair in pairs for _,b in pair)
    scaled = [(a*(unit//b),c*(unit//d)) for (a,b),(c,d) in pairs]
    ranks,limit,side = grid['errors'](scaled,unit,lo)[:3]
    if grid['errors'](scaled,unit,hi)[:3]!=(ranks,limit,side):
        raise ValueError('ambiguous order or active side')
    return ranks,limit


def classify(grid,data,errors,limit):
    result = {}
    for col,bill in enumerate(('literal','reduced')):
        work,size = col+2,col+4
        for view in ('raw','floor'):
            points = [(e if view=='raw' else max(e,limit), d[work],d[size])
                      for d,e in zip(data,errors,strict=True)]
            result[bill+'_'+view] = set(grid['front'](points))
        prices = {j:d[work]+32*d[size] for j,d in enumerate(data) if errors[j]<=limit}
        best = min(prices.values(),default=None)
        result[bill+'_price'] = {j for j,v in prices.items() if v==best}
    return result


def make(powers):
    grid,solver,tasks,ref = inputs(powers)
    grid['controls']()
    ref['controls'](False)
    sample = [(0.,0.,1,3,1,2),(0.,0.,1,3,1,2),(0.,0.,5,9,3,4)]
    alias = classify(grid,sample,[0,1,2],1)
    assert alias['literal_raw']=={0} and alias['reduced_floor']==alias['literal_price']=={0,1}
    assert not classify(grid,sample,[2,2,2],1)['literal_price']
    try:
        rank(grid,[(1.,1.)]*12800,F(9,10),F(11,10))
    except ValueError as ex:
        assert 'ambiguous' in str(ex)
    else:
        raise RuntimeError('accepted ambiguous rank')
    print('RANK_CONTROLS_OK floor tie, no pass, changing sign',flush=True)
    buf = io.BytesIO()
    keys = io.StringIO()
    keys.write('id,view,chart,steps\n')
    refs = io.StringIO()
    refs.write('id,lower,upper\n')
    with gzip.GzipFile(fileobj=buf,filename='',mode='wb',mtime=0,compresslevel=5) as paired:
        paired.write(b'id,chart,steps,literal,reduced,literal_ops,literal_size,reduced_ops,reduced_size\n')
        for task in tasks:
            name = task['id']
            lo,hi = ref['bounds'](task)
            ref['check_bracket'](task,lo,hi)
            refs.write(f'{name},{lo},{hi}\n')
            data = list(grid['evaluate'](task,solver))
            errors,limit = rank(grid,data,lo,hi)
            views = classify(grid,data,errors,limit)
            for i,(x,y,w,v,a,b) in enumerate(data):
                paired.write(grid['row'](name,i//128,i%128+1,x,y,w,a,v,b))
            for view, members in views.items():
                for j in sorted(members):
                    keys.write(f'{name},{view},{j//128},{j%128+1}\n')
            print('PAIR_OK',name,len(data),'passes',sum(e<=limit for e in errors),flush=True)
    return {'Grid.csv.gz':buf.getvalue(), 'Reference.csv':refs.getvalue().encode('ascii'),
            'Keys.csv':keys.getvalue().encode('ascii')}


def main():
    if not (__debug__ and sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode
            and sys.version_info[:3] == (3,10,21) and len(sys.argv)==1):
        raise ValueError('Use Windows CPython 3.10.21 -I -S -B check.py')
    pin(HERE/'Results.sha256','4ef3831872a8361a1fdf0d34bc5353f52336d8578f38fcb236db755676ebb50c')
    data = make(HERE.parent)
    actual = ''.join(sha256(raw).hexdigest()+'  '+name+'\n' for name,raw in data.items())
    if actual.encode() != (HERE/'Results.sha256').read_bytes():
        raise ValueError('different grid, bounds or keys')
    # Run the original recount and catalog plus the local K-only comparison.
    with TemporaryDirectory() as tmp:
        study = Path(tmp)
        (study/'Recount').mkdir()
        for name, raw in data.items():
            (study/name).write_bytes(raw)
        for name in ('Before.sha256','Inputs.csv','Vetoes.csv','Plan.md','Prediction.md',
                     'freeze.py','Results.sha256','Recount/Trips.csv','Atlas.csv','catalog.py','equal.py'):
            (study/name).write_bytes((HERE/name).read_bytes())
        cmd = [sys.executable,'-I','-S','-B']
        subprocess.run(cmd+[HERE/'Recount/recount.py','--study',study],check=True)
        subprocess.run(cmd+[study/'catalog.py'],check=True)
        subprocess.run(cmd+[study/'equal.py'],check=True)
    print('KEEP_OK 460800 pairs, six views, 36 trips, 216 comparisons')


if __name__=='__main__':
    main()
