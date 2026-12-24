"""Independent cost model. Standard library only, no solver imports."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from collections import Counter
import csv,hashlib,json
here=Path(__file__).resolve().parent
source=here.parent/'Unseen coefficients'
modes=('literal','reduced')
def need(ok,msg):
    if not ok:raise ValueError(msg)
def pin(file,hash_):
    need(hashlib.sha256((source/file).read_bytes()).hexdigest()==hash_,file)

axes='-2 -1 -1/2 log 1/2 1 3/2 2 3 4'.split()
def lines(k,m,n,chart):
    """Return setup work, step work and size for each implementation."""
    t,s=axes[chart//10],axes[chart%10]
    code=lambda z,price:0 if z=='1' else 5 if z=='log' else price
    literal=(5,44-6*(t=='log')-7*(s=='log'),code(t,8)+code(s,9))
    p,q=(F(1) if z=='log' else F(z) for z in (t,s))
    tv=m+1 if t=='log' else (m+1)/p-1
    sv=n-1 if s=='log' else (n-1)/q+1
    # Both log terms together cost one addition and one exponential.
    logs=(t=='log' and tv!=0)+(s=='log' and sv!=0)
    factors=(k*q!=p)+(tv!=0)+(sv!=0)-(logs==2)
    body=max(0,factors-1)+(tv not in (0,1))+(sv not in (0,1))+logs
    setup=2+2*(t!='1')+2*(s!='1')
    rate=5+5*(tv!=0)+2*body
    size=body+(t!='1')+2*(s!='1')
    return dict(literal=literal,reduced=(setup,rate,size))
def price(line,steps):
    b,v,s=line
    return b+v*steps+32*s
def check_candidate(c,chart,table,r):
    s=axes[chart%10]
    q=F(0 if s=='log' else s)
    need((c['chart'],c['time'],c['state'])==(chart,axes[chart//10],s),'chart')
    degree=3 if 5*r==4*q else 2
    need(q!=r and int(c['degree'])==degree,'order')
    # The printed 12-digit lead determines the ceiling even with rounding.
    a=abs(F(c['lead']))*10**6
    e=a/F(10**11)
    h=c['steps']
    need(type(h)==int and 1<=h<=10000 and (h-1)**degree<a-e<=a+e<=h**degree,'steps')
    for model in modes:
        need(c[model]==price(table[chart][model],h),'candidate bill')
def prepare():
    pin('Inputs.csv','7d228a535a27273045e5d69e71a92c7e5e8e8002b7ee7ffe83c49acd2770d916')
    pin('Predictions.json','8a7326783402d7ba53561e70870951177205c771cc5b1f5a87c641152bb07cbc')
    pin('Before scores.md','0794b6c48467a70d014736c795e14acbb20eb2e895515bf74f97ca9a5bf6b56d')
    pred=json.loads((source/'Predictions.json').read_bytes())
    with (source/'Inputs.csv').open(encoding='ascii',newline='') as f:rows=list(csv.DictReader(f))
    plan=product('-1/2 1/2 3/2 2'.split(),'-7/6 -3/4 2/3 7/5 8/5 9/5'.split(),
                 ['1/5','2/5'],['7/8','9/8'],[('1','3/2'),('3/2','1')])
    need(len(rows)==len(pred)==192,'count')
    tables={}
    summary=Counter()
    for i,(row,(p,r,k,y,(a,b))) in enumerate(zip(rows,plan),1):
        name=f'U{i:03}'
        p,r,k=map(F,(p,r,k))
        need((row['id'],F(row['k']),F(row['m']),F(row['n']),row['a'],row['b'],row['y0'])==
             (name,k,p-1,1-r,a,b,y),'plan')
        table=[lines(k,p-1,1-r,j) for j in range(100)]
        tables[name]=table
        d=pred[name]
        need(d['status']=='ok','status')
        choices=d['candidates']
        def rank(label):
            q=F(0 if label=='log' else label)
            return abs((q-r)*(5*r-4*q)),label!='1'
        states=list(dict.fromkeys([min(axes,key=rank),'1']))
        need(len(choices)==len(states),'deduplication')
        for c,s in zip(choices,states):
            check_candidate(c,10*axes.index(str(p))+axes.index(s),table,r)
        for m in modes:
            need(d[m]==min(choices,key=lambda c:(c[m],c['steps'],c['chart'])),'tie rule')
        summary['distinct']+=len(states)
        summary['same']+=d['literal']==d['reduced']
    c=pred['U001']['candidates'][0]
    for bad in [dict(c,literal=c['literal']+1),dict(c,reduced=c['reduced']-1),dict(c,steps=c['steps']+1)]:
        try:check_candidate(bad,c['chart'],tables['U001'],F(-7,6))
        except ValueError:continue
        raise ValueError('bad control accepted')
    print('COST_OK',len(tables),'inputs',len(tables)*200,'cost lines',summary['distinct'],'candidates',summary['same'],'same choices')
    print('REJECTED changed literal charge, reduced charge and step count')
    return tables,pred

if __name__=='__main__':prepare()
