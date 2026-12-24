"""Independent price crossing sweep. Rebuild bills from the compact lookup."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import csv,sys
here=Path(__file__).resolve().parent
def read(p):
    with (here/p).open(encoding='ascii',newline='') as f:return list(csv.DictReader(f))
def need(ok,msg):
    if not ok:raise ValueError(msg)
def cheapest(values):
    low=min(values.values())
    return {k for k,v in values.items() if v==low}
def price_pool(points):
    # Within a size group only least-work settings can win. Keep all such ties.
    widths={s for w,s in points.values()}
    by_size={s:min(a for a,b in points.values() if b==s) for s in widths}
    small={key:(w,s) for key,(w,s) in points.items() if by_size[s]==w}
    prices={F(1)}
    for a,b in combinations(widths,2):
        crossing=F(by_size[a]-by_size[b],b-a)
        if crossing>0:prices.add(crossing)
    out=set()
    for p in prices:
        out.update(cheapest({key:p.denominator*w+p.numerator*s for key,(w,s) in small.items()}))
    return out
def verify_ties():
    fake={'a':(6,1),'b':(4,2),'c':(2,3),'d':(4,2),'e':(2,4)}
    need(price_pool(fake)==set('abcd'),'isolated crossover or duplicate lost')
    need(cheapest({k:w for k,(w,s) in fake.items()})==set('ce'),'zero-only tie lost')
    fake['b']=fake['d']=(6,2)
    need(price_pool(fake)==set('ac'),'dominated choice selected')
verify_ties()
parent=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parent
lookup=parent/'All steps lookup'
source=parent/'Size replay'/'All size limits'
axes='-2 -1 -1/2 log 1/2 1 3/2 2 3 4'.split()
def bill(params,chart,n,m):
    t,s=axes[chart//10],axes[chart%10]
    if m=='literal':
        rate=44-6*(t=='log')-7*(s=='log')
        size=lambda a,d:0 if a=='1' else 5 if a=='log' else d
        return 5+n*rate,size(t,8)+size(s,9)
    k,x,y=params
    p,q=(F(1) if z=='log' else F(z) for z in (t,s))
    tv=x+1 if t=='log' else (x+1)/p-1
    sv=y-1 if s=='log' else (y-1)/q+1
    logs=sum(z=='log' and e!=0 for z,e in ((t,tv),(s,sv)))
    factors=(k*q!=p)+(tv!=0)+(sv!=0)-(logs==2)
    body=max(factors-1,0)+logs+(tv not in (0,1))+(sv not in (0,1))
    base=2+2*(t!='1')+2*(s!='1')
    return base+n*(5+5*(tv!=0)+2*body),body+(t!='1')+2*(s!='1')
def code(r):return r['chart']+'/'+r['steps']
def case(r):return r['id'],r['model']
def group(file):
    d=defaultdict(list)
    for r in read(file):d[case(r)].append(r)
    return d
settings=group(lookup/'Settings.csv')
prior=group(lookup/'Choices.csv')
front=group(source/'Completing size Frontiers.csv')
caps=group(source/'Cap ties.csv')
totals=group('Tasks.csv')
expected={(f'B{i:03}',m) for i in range(1,257) for m in ('literal','reduced')}
need(all(set(d)==expected for d in [settings,prior,front,caps,totals]),'case coverage')
budgets={(r['id'],r['model'],int(r['cap'])):r for r in read('Budgets.csv')}
need(len(budgets)==len(read('Budgets.csv'))==3616,'duplicates or missing caps')
stats=defaultdict(list)
for (name,m),settings_rows in settings.items():
    pair=name,m
    params,={tuple(F(r[z]) for z in ('k','m','n')) for r in prior[pair]}
    widths={bill(params,i,1,m)[1] for i in range(100)}
    known={}
    for r in settings_rows:
        i,n=int(r['chart']),int(r['steps'])
        need(0<=i<100 and n>0 and (axes[i//10],axes[i%10])==(r['time'],r['state']),'label')
        point=bill(params,i,n,m)
        need(point==(int(r['work']),int(r['size'])) and code(r) not in known,'bill')
        known[code(r)]=point
    efficient={k:v for k,v in known.items() if not any(a<=v[0] and b<=v[1] and (a,b)!=v
               for a,b in known.values())}
    need(efficient=={code(r):(int(r['work']),int(r['size'])) for r in front[pair]}
         and len(efficient)==len(front[pair]),'Pareto set')
    positive=price_pool(known)
    free=cheapest({k:w for k,(w,s) in known.items()})
    need(cheapest({k:w+32*s for k,(w,s) in known.items()})=={code(r) for r in prior[pair]},'price 32')
    for r in front[pair]:
        need((r['unique']=='1')==(list(known.values()).count(known[code(r)])==1),'strict tie')
        need((r['unsupported']=='0')==(code(r) in positive),'crossing check')
    hard={int(r['cap']):r for r in caps[pair]}
    need(set(hard)==widths and len(hard)==len(caps[pair]),'attainable sizes')
    results=[]
    for cap in widths:
        row=budgets[name,m,cap]
        available={k:w for k,(w,s) in known.items() if s<=cap}
        opt=cheapest(available)
        p=cheapest({k:available[k] for k in positive if k in available})
        p0=cheapest({k:available[k] for k in free|positive if k in available})
        need(opt==set(row['cap_winners'].split())==set(hard[cap]['winners'].split()),'cap ties')
        need(p==set(row['positive_winners'].split()),'positive ties')
        need(p0==set(row['nonnegative_winners'].split()),'zero ties')
        a=min(available.values())
        b=min(available[k] for k in p)
        need(b==min(available[k] for k in p0) and a==int(hard[cap]['work']),'work')
        need((a,b,b-a,F(b,a),F(b-a,a))==(int(row['cap_work']),int(row['restricted_work']),
              int(row['extra']),F(row['ratio']),F(row['extra_fraction'])),'amounts')
        results.append((b-a,F(b,a)))
        stats[m].append((name,cap,b-a,F(b,a),p!=p0))
    t,=totals[pair]
    need((len(results),sum(a>0 for a,b in results),max(a for a,b in results),max(b for a,b in results))==
         (int(t['caps']),int(t['gaps']),int(t['max_extra']),F(t['max_ratio'])),'task totals')
    if pair==('B136','literal'):
        need(positive=={'37/3','55/29'} and known['43/6']==(227,13) and known['37/3']==(119,14)
             and known['55/29']==(1281,0),'B136')
        need(119+83*14==1281 and all(w+83*s>1281 for k,(w,s) in known.items() if k not in positive),
             'B136 crossover')
ids=[]
for model,expected in [('literal',(2048,274,138,25)),('reduced',(1568,13,13,8))]:
    v=stats[model]
    gaps=[x for x in v if x[2]>0]
    ids.append({x[0] for x in gaps})
    counts=len(v),len(gaps),len(ids[-1]),sum(x[4] for x in v)
    need(counts==expected,'budget and zero-price counts')
    print(model,'budgets, gaps, tasks with gaps, changed zero ties',counts)
    for field in [2,3]:
        worst=max(x[field] for x in v)
        item,=[x for x in v if x[field]==worst]
        print('unique maximum',item[0],item[1],worst)
need(len(ids[0]|ids[1])==141 and len(ids[0]&ids[1])==10,'union and intersection')
print('PASS 512 frontiers and 3616 cap rows, independent prices, tie controls and B136')
