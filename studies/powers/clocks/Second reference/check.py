"""Check every recorded valid error order and joint threshold. No solver imports."""
import csv, hashlib, io, sys
from pathlib import Path
from collections import defaultdict, Counter
from decimal import Decimal as D, localcontext
here=Path(__file__).resolve().parent
src=here.parent/'More clocks'
sys.path.insert(0,str(here))
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def require(ok,why):
    if not ok:
        raise ValueError(why)
require(digest(src/'Frozen.txt')=='b6d475069c50501b85951ccc107d59a4361e3bc220118c1a6087354a5a23b728','freeze')
for line in (src/'Frozen.txt').read_text('ascii').splitlines():
    sha,file=line.split('  ')
    if file in ('Inputs.csv','../Second reference/bounds.py'):
        require(digest(src/file)==sha,'source '+file)
from bounds import F, decode, label, endpoint, compare

def table(name,rows,write):
    buf=io.StringIO()
    csv.writer(buf,lineterminator='\n').writerows(rows)
    out=here/name
    if write:
        with out.open('xb') as f:
            f.write(buf.getvalue().encode('ascii'))
    require(out.read_bytes()==buf.getvalue().encode('ascii'),'drift '+name)

def decstr(v):
    z=v*10**100
    require(z.denominator==1,'decimal conversion')
    return str(z//10**100)+'.'+str(int(z)%10**100).zfill(100)

with (src/'Inputs.csv').open(encoding='ascii') as f:
    cases=list(csv.DictReader(f))
require([c['id'] for c in cases]==['V%03d'%i for i in range(1,97)],'input IDs')
refs={c['id']:endpoint(c) for c in cases}
require(all(l>0 and h>=l and h-l<=F(2,10**100) for l,h in refs.values()),'width')
table('Reference.csv',[['id','lower','upper']]+[[k,decstr(l),decstr(h)] for k,(l,h) in refs.items()],
      sys.argv[1:]==['--references'])
print('PASS 96 rational enclosures',digest(here/'Reference.csv'))
if sys.argv[1:]==['--references']:
    sys.exit(0)

def decimal_ref(c,precision):
    with localcontext() as ctx:
        ctx.prec=precision
        def dec(v):
            q=F(c[v])
            return D(q.numerator)/D(q.denominator)
        k,m,n,a,b,y=map(dec,'k m n a b y0'.split())
        p,r=m+1,1-n
        return F((y**r+r*k*(b**p-a**p)/p)**(1/r))

def verify_label(box,pair,flag):
    decision=label(box,pair)
    require(decision is not None,'unresolved threshold')
    require(str(int(decision))==flag,'incorrect pass flag')

def check_order(box,first,second,expected):
    actual=compare(box,first,second)
    require(actual is not None,'unresolved ranking')
    require(actual==expected,'incorrect ranking')

groups=defaultdict(dict)
phases=Counter()
with (src/'Trials.csv').open(encoding='ascii') as f:
    records=csv.DictReader(f)
    require(records.fieldnames=='id chart steps literal reduced passed phase'.split(),'trial fields')
    for v in records:
        name=v['id']
        key=int(v['chart']),int(v['steps'])
        require(name in refs and 0<=key[0]<100 and 0<key[1]<=10000,'bad key')
        require(key not in groups[name],'duplicate')
        groups[name][key]=v['literal'],v['reduced'],v['passed']
        phases[v['phase']]+=1
require(set(groups)==set(refs),'missing tasks')
summary=[['id','trials','invalid','passes','adjacent','ties','closest_chart','steps','gap_ppm','order_sha256']]
counts=Counter()
control=False
closest=None
for c in cases:
    i=c['id']
    box=refs[i]
    ref=decimal_ref(c,130)
    ref90=decimal_ref(c,90)
    require(box[0]<=ref<=box[1],'130 digit reference outside enclosure')
    ordered=[]
    passes=0
    for key,(x,y,flag) in groups[i].items():
        pair=decode(x),decode(y)
        verify_label(box,pair,flag)
        if None in pair:
            continue
        passes+=int(flag)
        e=max(abs(z-ref) for z in pair)
        e90=max(abs(z-ref90) for z in pair)
        require((e*10**6<=ref)==(e90*10**6<=ref90)==bool(int(flag)),'decimal labels')
        ordered.append((e,key,pair,e90))
    ordered.sort()
    require(len(ordered)>1,'insufficient rows')
    ties=0
    h=hashlib.sha256()
    for j,(err,key,pair,e90) in enumerate(ordered):
        sign=-1
        if j:
            prev,_,last,prev90=ordered[j-1]
            sign=0 if prev==err else -1
            require((prev90==e90 if sign==0 else prev90<e90),'90 digit ranking')
            check_order(box,last,pair,sign)
            ties+=sign==0
            if not control and sign:
                for fn,args,msg in [(check_order,(box,pair,last,-1),'incorrect ranking'),
                                    (verify_label,(box,pair,str(int(err*10**6>ref))),'incorrect pass flag')]:
                    try:
                        fn(*args)
                    except ValueError as exc:
                        require(str(exc)==msg,'wrong failure')
                    else:
                        raise ValueError('accepted mutation')
                control=True
        h.update(('%d,%d,%d\n'%(*key,sign)).encode('ascii'))
    gap,key=min((abs(e*10**6-ref)/ref,k) for e,k,_,_ in ordered)
    closest=min(closest or (gap,i,key),(gap,i,key))
    total=len(groups[i])
    invalid=total-len(ordered)
    counts.update(dict(trials=total,passes=passes,invalid=invalid,adjacent=len(ordered)-1,ties=ties))
    summary.append([i,total,invalid,passes,len(ordered)-1,ties,*key,format(float(gap),'.12g'),h.hexdigest()])
require(control,'no mutation check')
print('PASS wrong pass flag and reversed ranking rejected')
print(counts,phases,'nearest ppm margin',float(closest[0]),closest[1:])
table('Checks.csv',summary,sys.argv[1:]==['--seal'])
seal=[['name','sha256']]+[[f.name,digest(f)] for f in (src/'Trials.csv',here/'Reference.csv',here/'Checks.csv')]
table('Receipt.csv',seal,sys.argv[1:]==['--seal'])
print('PASS threshold and full within-task raw ranking',digest(here/'Checks.csv'))

