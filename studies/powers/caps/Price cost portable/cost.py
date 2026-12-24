"""Compute the extra work from restricting a cap decision to price winners."""
import csv,io,sys
from fractions import Fraction as Q
from pathlib import Path
from collections import defaultdict
here=Path(__file__).resolve().parent
parent=Path(sys.argv[1]) if len(sys.argv)>1 else here.parent
src=parent/'Size replay'/'All size limits'
def read(name):
    with (src/name).open(encoding='ascii',newline='') as f:return list(csv.DictReader(f))
def need(ok,msg):
    if not ok:raise ValueError(msg)
def emit(name,rows):
    s=io.StringIO()
    w=csv.DictWriter(s,rows[0].keys(),lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
    raw=s.getvalue()
    p=here/name
    need(p.read_text('ascii')==raw,name)
def group(r):return r['id'],r['model']
def allowed(r):
    return r['price_ceiling']=='unbounded' or (Q(r['price_ceiling'])>0 and Q(r['price_floor'])<=Q(r['price_ceiling']))
def best(points,cap):
    subset={k:w for k,(w,s) in points.items() if s<=cap}
    value=min(subset.values())
    return value,' '.join(sorted(k for k,v in subset.items() if v==value))

front=defaultdict(dict)
winners=defaultdict(dict)
for r in read('Completing size Frontiers.csv'):
    need(r['complete']=='1','open')
    key=r['chart']+'/'+r['steps']
    point=int(r['work']),int(r['size'])
    front[group(r)][key]=point
    if allowed(r):winners[group(r)][key]=point
with (parent/'All steps lookup'/'Settings.csv').open(encoding='ascii',newline='') as f:
    lines={(r['id'],r['model'],r['chart']+'/'+r['steps']):r for r in csv.DictReader(f)}
zero=defaultdict(dict)
for r in read('Price coverage.csv'):
    need(r['zero_unchecked_charts']=='0','unknown zero tie')
    for key in r['price_zero_known'].split():
        line=lines[(*group(r),key)]
        zero[group(r)][key]=(int(line['work']),int(line['size']))
rows=[]
for r in read('Cap ties.csv'):
    k=group(r)
    cap,w=int(r['cap']),int(r['work'])
    need(best(front[k],cap)[0]==w,'cap frontier cross-check')
    restricted,keys=best(winners[k],cap)
    nonnegative,extra=best({**winners[k],**zero[k]},cap)
    need(0<w<=restricted==nonnegative,'work ordering')
    rows.append(dict(id=k[0],model=k[1],cap=cap,cap_work=w,cap_winners=r['winners'],
        restricted_work=restricted,positive_winners=keys,nonnegative_winners=extra,
        extra=restricted-w,ratio=str(Q(restricted,w)),extra_fraction=str(Q(restricted-w,w))))
need(len(rows)==len({(r['id'],r['model'],r['cap']) for r in rows})==3616,'grid')
emit('Budgets.csv',rows)
tasks=[]
for name,m in sorted(front):
    part=[r for r in rows if group(r)==(name,m)]
    tasks.append(dict(id=name,model=m,caps=len(part),gaps=sum(r['extra']>0 for r in part),
        max_extra=max(r['extra'] for r in part),max_ratio=str(max(Q(r['ratio']) for r in part))))
emit('Tasks.csv',tasks)
sets=[]
for m in ('literal','reduced'):
    part=[r for r in rows if r['model']==m]
    gaps=[r for r in part if r['extra']]
    sets.append({r['id'] for r in gaps})
    print(m,len(gaps),'of',len(part),'budgets;',len(sets[-1]),'tasks;',sum(r['positive_winners']!=r['nonnegative_winners'] for r in part),'changed sets at zero')
    for key in ['extra','ratio']:
        top=max(Q(r[key]) for r in gaps)
        worst=[r for r in gaps if Q(r[key])==top]
        print(key,top,'at',len(worst),'caps',worst[:2])
print('Tasks in either',len(set.union(*sets)),'both',len(set.intersection(*sets)))
print('PASS zero changes no work optimum')
