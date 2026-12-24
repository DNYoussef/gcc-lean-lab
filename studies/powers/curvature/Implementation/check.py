"""Enclose the exact-rational midpoint discretization and replay both original kernels."""
import argparse
import csv
from fractions import Fraction as F
from functools import lru_cache
import gzip
import importlib.util
import itertools
from pathlib import Path
import sys
from types import SimpleNamespace

S = 10**21
HERE = Path(__file__).resolve().parent
CHARTS = (86,87,88,89,96,97,98,99)


def need(ok, why):
    if not ok:
        raise ValueError(why)


def root(n, d):
    y = 1 << ((n.bit_length()+d-1)//d)
    while True:
        b = ((d-1)*y + n//(y**(d-1)))//d
        if b >= y:
            return y
        y = b


def power(a,b,ex):
    """Floor of S*(a/b)^ex on positive rationals, with integer certificate."""
    n,d=ex.numerator,ex.denominator
    if n<0:
        a,b,n=b,a,-n
    numerator=S**d*a**n
    denominator=b**n
    k=root(numerator//denominator,d)
    need(k**d*denominator <= numerator < (k+1)**d*denominator,'root')
    return k


@lru_cache(maxsize=32768)
def timepower(t,alpha):
    return power(t.numerator,t.denominator,alpha)


def integral_step(lo,hi,mid_lo,mid_hi,t,step,c,alpha,beta):
    v=timepower(t,alpha)
    a,b=power(mid_lo,S,beta),power(mid_hi,S,beta)+1
    h=step*c
    den=h.denominator*S
    lower_increment = h.numerator*v*a//den
    upper_increment = (h.numerator*(v+1)*b + den-1)//den
    return lo+lower_increment, hi+upper_increment


def ideal(p,q,n):
    c=q/(6*p)
    alpha,beta=-1-F(2,p),1+F(9,10)/q
    h=(F(4,3)**p-1)/n
    lo=hi=S
    peak=hi
    for i in range(n):
        t=1+i*h
        a,b=integral_step(lo,hi,lo,hi,t,h/2,c,alpha,beta)
        lo,hi=integral_step(lo,hi,a,b,t+h/2,h,c,alpha,beta)
        need(min(lo,a)>=S and max(b,hi)<=3*S//2,'ideal stage/state outside tube')
        peak=max(peak,b,hi)
    return F(power(lo,S,1/q),S),F(power(hi,S,1/q)+1,S),F(peak,S)


def check_pair(row, chart, n, lit, red):
    need((row['id'],int(row['chart']),int(row['steps']),row['invalid'])==
         ('V001',chart,n,'0'), 'archive key mismatch')
    need(lit.hex()==float(row['literal']).hex() and red.hex()==float(row['reduced']).hex(),
         'archive endpoint mismatch')


def run(powers, reader, plant):
    need(sys.version_info[:3]==(3,10,21),'use CPython 3.10.21 for bitwise replay')
    spec=importlib.util.spec_from_file_location('power_grid',powers/'grid/verify.py')
    grid=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(grid)
    pins,solve,tasks,_=grid.inputs(powers)
    task=tasks[0]
    data={k:F(task[k]) for k in ('k','m','n','a','b','y0')}
    need(task['id']=='V001' and list(data.values())==[F(1,6),-3,F(19,10),1,F(4,3),1],'inputs')
    # Limit the public grid evaluator to the eight requested chart programs.
    # It retains its original kernels, loop over counts, and call validation.
    selected=SimpleNamespace(AXES=[solve.AXES[c] for c in CHARTS],
                             compile_body=solve.compile_body,score=solve.score,
                             audit=solve.audit,replay=solve.replay)
    generated=grid.evaluate(task,selected)
    rows=None
    if reader is not None:
        archive=reader/'New equations/Full V frontier/Cells.csv.gz'
        need(grid.file_hash(archive)==pins['Cells.csv.gz'],'archive digest mismatch')
        with gzip.open(archive,'rt',encoding='ascii',newline='') as f:
            rows=list(itertools.islice(csv.DictReader(f),12800))
        need(len(rows)==12800,'incomplete V001 archive')
    control={'id':'V001','chart':'86','steps':'1','invalid':'0','literal':'1','reduced':'1'}
    check_pair(control,86,1,1.0,1.0)
    try:
        check_pair(control,86,1,1.0,1.0000000000000002)
    except ValueError as exc:
        need(str(exc)=='archive endpoint mismatch','wrong archive control failure')
    else:
        raise ValueError('altered archive endpoint accepted')
    print('ALTERED_ARCHIVE_ENDPOINT_REJECTED')
    worst={}; peak=F(1); width=0
    for chart in CHARTS:
        clock,state=solve.AXES[chart]
        p,q=int(clock),F(state)
        need((p,q)==((3,4)[chart//10-8],[F(3,2),2,3,4][chart%10-6]),'misidentified chart')
        expected=[('v',-1-F(2,p)),('u',1+F(9,10)/q)]
        _,_,c,terms,logs=solve.audit.expression(data['k'],data['m'],data['n'],clock,state)
        need((c,terms,logs)==(q/(6*p),expected,[]),'compiled slope')
        for n in range(1,129):
            a,b,top=ideal(p,q,n)
            peak=max(peak,top);width=max(width,b-a)
            lit,red,_,_,_,_=next(generated)
            if rows is not None:
                check_pair(rows[chart*128+n-1],chart,n,lit,red)
            if plant and chart==86 and n==1:
                red += 1e-7
            for label,v in [('literal',lit),('reduced',red)]:
                miss=max(abs(F(v)-a),abs(F(v)-b))
                need(miss<F(1,10**8),'endpoint discrepancy above 0.01 ppm')
                worst[label]=max(worst.get(label,(0,0,0)),(miss,chart,n))
    need(next(generated,None) is None,'unexpected extra settings')
    if rows is not None:
        print('ARCHIVE_PAIRS_MATCH 2048 binary64 endpoints')
    for label,(err,c,n) in worst.items():
        need(err < F(1097,10**18),'recorded error budget exceeded')
        print(label,'max certified absolute discrepancy <=',format(float(err),'.9e'),'at',c,n)
    print('maximum ideal stage/state upper bound',format(float(peak),'.12f'))
    print('maximum physical endpoint enclosure width',format(float(width),'.5e'))
    print('KERNEL_ENCLOSURE_OK 1024 settings, 2048 regenerated binary64 endpoints')


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--powers',type=Path,default=HERE.parents[1],help='public studies/powers tree')
    cli.add_argument('--reader',type=Path,help='optional comparison with an existing historical reader')
    cli.add_argument('--plant',action='store_true')
    opt=cli.parse_args()
    run(opt.powers.resolve(),opt.reader,opt.plant)
