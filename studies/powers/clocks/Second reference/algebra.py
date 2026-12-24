"""Independent V-only proof using A+B*sqrt(3), with no imports from the scorer."""
from fractions import Fraction as Q
from pathlib import Path
from collections import defaultdict
import csv, hashlib

here=Path(__file__).resolve().parent
src=here.parent/'More clocks'
def need(ok,msg):
    if not ok:
        raise ValueError(msg)

def read(path):
    with path.open(encoding='ascii') as f:
        yield from csv.DictReader(f)

def cube_clock(x,s):
    if s.denominator==1:
        return x**int(s),Q(0)
    need(s==Q(3,2) and x in (1,Q(4,3)),'clock')
    return (Q(1),Q(0)) if x==1 else (Q(0),Q(8,9))

def sign(a,b):
    if a*b>=0:
        return (a+b>0)-(a+b<0)
    d=a*a-3*b*b
    return ((a>0)-(a<0))*((d>0)-(d<0))

def bracket(c,l,h):
    k,m,n,x,y,y0=[Q(c[v]) for v in 'k m n a b y0'.split()]
    s,r=m+1,1-n
    need(y0==1 and x>0 and y>0 and s*r!=0 and h>=l>0,'domain')
    a,b=cube_clock(x,s)
    d,e=cube_clock(y,s)
    A,B=1+(d-a)*r*k/s,(e-b)*r*k/s
    need(sign(A,B)>0,'physical singularity')
    C,D=Q(1),Q(0)
    for _ in range(r.denominator):
        C,D=C*A+3*D*B,D*A+C*B
    left,right=sorted((l**r.numerator,h**r.numerator))
    need(sign(C-left,D)>=0 and sign(C-right,D)<=0,'missed algebraic endpoint')

def error_box(x,y,l,h):
    # Endpoint-relative error is max(high/truth-1, 1-low/truth).
    a,b=sorted((x,y))
    return max(0,b/h-1,1-a/l),max(b/l-1,1-a/h)

def check_flag(low,high,flag):
    if flag=='1':
        need(high*10**6<=1,'false pass')
    else:
        need(flag=='0' and low*10**6>1,'false failure')

def rejects(test,args,msg):
    try:
        test(*args)
    except ValueError as exc:
        need(str(exc)==msg,'wrong control')
    else:
        raise ValueError('mutation accepted')

def separate(a,b):
    need(a<b,'overlapping or reversed errors')

for path,expected in [(src/'Trials.csv','f69ea7e16314be1a99fc48eac2c62a44d98f34fa2e9fb4a51561af857e38c8fd'),
                      (src/'Inputs.csv','afb2e3b5a4d6217415d04cc30540c5fc700d51d0fc1cfdfbdb756154d0d1d049')]:
    need(hashlib.sha256(path.read_bytes()).hexdigest()==expected,'archive changed')
cases={r['id']:r for r in read(src/'Inputs.csv')}
refs={r['id']:(Q(r['lower']),Q(r['upper'])) for r in read(here/'Reference.csv')}
checks={r['id']:r for r in read(here/'Checks.csv')}
need(len(cases)==96 and cases.keys()==refs.keys()==checks.keys(),'cases')
for i,c in cases.items():
    l,h=refs[i]
    bracket(c,l,h)
    need(h-l==Q(1,10**100),'width')
rejects(bracket,(c,l+1,h+1),'missed algebraic endpoint')
print('PASS 96 direct algebraic brackets, shifted bracket rejected')
groups=defaultdict(list)
passes=0
near=None
for v in read(src/'Trials.csv'):
    i=v['id']
    x,y=map(lambda s:Q(float(s)),(v['literal'],v['reduced']))
    need(min(x,y)>0,'invalid')
    low,high=error_box(x,y,*refs[i])
    flag=v['passed']
    check_flag(low,high,flag)
    passes+=int(flag)
    c,n=int(v['chart']),int(v['steps'])
    groups[i].append((low,high,c,n))
    gap=low*10**6-1 if flag=='0' else 1-high*10**6
    if near is None or gap<near[0]:
        near=(gap,i,c,n)
rejects(check_flag,(low,high,str(1-int(flag))),'false pass' if flag=='0' else 'false failure')
need(groups.keys()==cases.keys(),'missing task')
adjacent=0
for i,entries in groups.items():
    entries.sort()
    prev=None
    digest=hashlib.sha256()
    for low,high,c,n in entries:
        if prev is not None:
            separate(prev,low)
            adjacent+=1
        digest.update(('%d,%d,-1\n'%(c,n)).encode('ascii'))
        prev=high
    need(digest.hexdigest()==checks[i]['order_sha256'],'order disagreement')
rejects(separate,(entries[-1][1],entries[0][0]),'overlapping or reversed errors')
need(near[0]>Q(19432,10**9),'margin')
print('PASS disjoint raw order',adjacent,'adjacent comparisons and',passes,'passes')
print('PASS rejected flipped flag and reversed order. Minimum margin ppm',float(near[0]),near[1:])
