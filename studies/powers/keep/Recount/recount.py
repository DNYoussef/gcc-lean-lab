"""Independent recount of the K-panel menu. Python 3.10+, standard library only."""
import argparse
from array import array
from collections import defaultdict
import csv
import io
from fractions import Fraction as F
import gzip
from itertools import groupby, product
import math
from pathlib import Path

HERE=Path(__file__).resolve().parent
AXIS=tuple(map(F,("-2","-1","-1/2","0","1/2","1","3/2","2","3","4")))
CLOCKS=tuple(map(F,("47/16","3","49/16","63/16","4","65/16")))
STATES=tuple(map(F,("29/20","33/20","12/5")))
N=12800
RECT=set(range(86,90))|set(range(96,100))
BILLS=("literal","reduced")
VIEWS=tuple(b+"_"+o for b in BILLS for o in ("raw","floor","price"))
RULES=("delete","exact_leading","nearest_leading","nearest_state","nearest_row","abstain")
GRID="id,chart,steps,literal,reduced,literal_ops,literal_size,reduced_ops,reduced_size".split(",")


def need(condition,message):
    if not condition:
        raise ValueError(message)


def records(path,expected):
    op=gzip.open if path.suffix==".gz" else open
    with op(path,"rt",encoding="ascii",newline="") as stream:
        reader=csv.reader(stream,strict=True)
        names=next(reader,[])
        need(len(names)==len(expected) and set(names)==set(expected),"wrong headers in "+path.name)
        idx=list(map(names.index,expected))
        for row in reader:
            need(len(row)==len(names),"bad row width in "+path.name)
            yield [row[i] for i in idx]


def inputs(study):
    expected={}
    for i,(s,r,(a,b)) in enumerate(product(CLOCKS,STATES,((F(1),F(4,3)),(F(4,3),F(1)))),1):
        expected[f"K{i:03}"]=(F(1,7),s-1,1-r,a,b,F(1))
    got={}
    for t,*x in records(study/"Inputs.csv","id,k,m,n,a,b,y0".split(",")):
        need(t not in got,"duplicate input "+t)
        got[t]=tuple(map(F,x))
    need(got==expected,"panel input or identity differs from plan")
    refs={}
    for t,lower,upper in records(study/"Reference.csv",["id","lower","upper"]):
        lo,hi=F(lower),F(upper)
        need(t not in refs and 0<lo<=hi,"invalid reference "+t)
        refs[t]=(lo,hi)
    need(set(refs)==set(got),"missing or unknown reference")
    return got,refs


class Menu:
    def __init__(self,n):
        self.present=bytearray(n)
        self.ends=[array("d",[0])*n for _ in range(2)]
        self.cost=[array("q",[0])*n for _ in range(4)]

    def add(self,i,observations,resources):
        need(0<=i<len(self.present) and not self.present[i],"duplicate or invalid grid key")
        xs=tuple(map(float,observations))
        ws=tuple(map(int,resources))
        need(len(xs)==2 and all(math.isfinite(x) and x>0 for x in xs),"invalid physical endpoints")
        need(len(ws)==4 and all(x>=0 for x in ws),"invalid cost")
        for col,x in zip(self.ends,xs): col[i]=x
        for col,x in zip(self.cost,ws): col[i]=x
        self.present[i]=1


def index(c,n):
    chart,count=int(c),int(n)
    need(0<=chart<100 and 1<=count<=128,"out-of-menu key")
    return chart*128+count-1


def data(study,ids):
    menus={t:Menu(N) for t in ids}
    for t,c,n,x,y,w,s,v,h in records(study/"Grid.csv.gz",GRID):
        need(t in menus,"unknown grid id "+t)
        menus[t].add(index(c,n),(x,y),(w,s,v,h))
    need(all(all(m.present) for m in menus.values()),"missing grid key")
    return menus


def ranked(menu,lo,hi):
    # Scale all dyadic endpoints to a common integer unit. At a fixed true
    # endpoint y, the relative errors have the same ordering as their numerators.
    pairs=[tuple(v.as_integer_ratio() for v in xy) for xy in zip(*menu.ends)]
    unit=max(d for pair in pairs for _,d in pair)
    ends=[tuple(sorted(n*(unit//d) for n,d in pair)) for pair in pairs]
    a,b=lo*unit,hi*unit
    lp,ld=a.as_integer_ratio();hp,hd=b.as_integer_ratio()
    def distance(i,p,d):
        left,right=ends[i]
        return max(p-left*d,right*d-p)
    low=[distance(i,lp,ld) for i in range(len(ends))]
    high=[distance(i,hp,hd) for i in range(len(ends))]
    # dist(i,y) switches branches only at the middle of i's two endpoints.
    # Store just the switch points strictly inside the reference enclosure.
    switches={}
    for i,(left,right) in enumerate(ends):
        p=left+right
        if 2*lp<p*ld and p*hd<2*hp:
            switches[i]=p
    ordered=sorted(range(len(ends)),key=low.__getitem__)
    ranks=[0]*len(ends)
    for i,j in zip(ordered,ordered[1:]):
        different=low[i]!=low[j]
        def ordered_pair(x,y): return x<y if different else x==y
        need(ordered_pair(high[i],high[j]),f"uncertain raw order: indices {i} and {j}")
        for k in (i,j):
            if k in switches:
                p=switches[k]
                need(ordered_pair(distance(i,p,2),distance(j,p,2)),f"interior raw-order change: {i} and {j}")
        ranks[j]=ranks[i]+int(different)
    passed=[]
    for i in range(len(ends)):
        margins=[10**6*low[i]-lp,10**6*high[i]-hp]
        if i in switches:
            p=switches[i]
            margins.append(10**6*distance(i,p,2)-p)
        if max(margins)<=0:
            passed.append(True)
        elif min(margins)>0:
            passed.append(False)
        else:
            raise ValueError(f"uncertain one-ppm classification: index {i}")
    # All passers tie after flooring. Preserve the original order of misses.
    floors=[0 if ok else 1+rank for ok,rank in zip(passed,ranks)]
    return ranks,floors,passed


def frontier(points):
    # Lexicographic sorting puts every possible dominator first. Group equal
    # triples so a tied point never removes another identity with the same triple.
    out=set()
    best={}
    indices=sorted(range(len(points)),key=points.__getitem__)
    for (work,size,error),members in groupby(indices,key=points.__getitem__):
        if all(cost>size or prior>error for cost,prior in best.items()):
            out.update(members)
            best[size]=error
    return out


def memberships(menu,lo,hi):
    ranks,floors,passed=ranked(menu,lo,hi)
    views={}
    for j,b in enumerate(BILLS):
        work,size=menu.cost[2*j:2*j+2]
        for loss,score in (("raw",ranks),("floor",floors)):
            views[b+"_"+loss]=frontier(list(zip(work,size,score)))
        eligible={i:work[i]+32*size[i] for i,ok in enumerate(passed) if ok}
        p=min(eligible.values(),default=None)
        views[b+"_price"]={i for i,x in eligible.items() if x==p}
    return views,sum(passed)


def choices(score):
    vals=list(map(score,AXIS))
    return {i for i,v in enumerate(vals) if v==min(vals)}


def cuts(s,r):
    exact={i for i,p in enumerate(AXIS) if s==p}
    clock=choices(lambda p:abs(p-s))
    lead=choices(lambda q:abs((q-r)*(5*r-4*q)))
    close=choices(lambda q:abs(q-r))
    def pairs(a,b): return {10*i+j for i,j in product(a,b)}
    ex=pairs(exact,lead)
    keep=(set(),ex,pairs(clock,lead),pairs(clock,close),pairs(clock,range(10)),ex if exact else RECT)
    return {rule:RECT-protected for rule,protected in zip(RULES,keep)}

def losses(t,s,r,views,npass):
    original_front=set.union(*(views[b+"_"+q] for b in BILLS for q in ("raw","floor")))
    original_price=views["literal_price"]|views["reduced_price"]
    rows=[]
    for rule,charts in cuts(s,r).items():
        removed={c*128+n for c in charts for n in range(128)}
        lf=removed&original_front; lp=removed&original_price
        labels=lambda values:" ".join(f"{i//128}/{i%128+1}" for i in sorted(values))
        rows.append(dict(id=t,clock_match="exact" if s in AXIS else "absent",rule=rule,
             removed=len(removed),passers=npass,no_passer=int(npass==0),
             **{v+"_lost":len(removed&views[v]) for v in VIEWS},
             unique_front_lost=len(lf),unique_price_lost=len(lp),
             unique_across_all_lost=len(lf|lp),trip_front_loss=int(bool(lf)),trip_price_loss=int(bool(lp)),
             lost_front_keys=labels(lf),lost_price_keys=labels(lp)))
    return rows


def compare(actual,expected):
    for t in actual:
        for v in VIEWS:
            found=actual[t][v]; stated=expected[t][v]
            if found!=stated:
                brief=lambda ids:[(i//128,i%128+1) for i in sorted(ids)[:4]]
                raise ValueError(f"{t} {v}: missing in Keys.csv {brief(found-stated)}; extra {brief(stated-found)}")


def check_keys(study,actual):
    expected={t:{v:set() for v in VIEWS} for t in actual}
    for t,v,c,n in records(study/"Keys.csv",["id","view","chart","steps"]):
        need(t in expected and v in VIEWS,"unrecognized Keys.csv identity")
        i=index(c,n);bucket=expected[t][v]
        need(i not in bucket,"duplicate Keys.csv identity")
        bucket.add(i)
    compare(actual,expected)


def totals(trips):
    out=[]
    for match,rule in product(("all","exact","absent"),RULES):
        g=[r for r in trips if r["rule"]==rule and (match=="all" or r["clock_match"]==match)]
        out.append(dict(clock_match=match,rule=rule,trips=len(g),
             **{k:sum(row[k] for row in g) for k in g[0] if isinstance(g[0][k],int)}))
    return out


def expect_failure(fn,part):
    try:
        fn()
    except ValueError as e:
        need(part in str(e),"unexpected rejection: "+str(e))
    else:
        raise ValueError("negative control accepted: "+part)


def controls():
    def make(ends,costs,order):
        m=Menu(len(ends))
        for i in order:
            m.add(i,ends[i],costs[i])
        return m
    # Two distinct settings achieve the same frontier vector and exact
    # one-ppm price. A more expensive zero-error alternative loses the floor.
    xs=[(1000001,1000000)]*2+[(1000000,1000000),(1000010,1000010)]
    cs=[(8,1,8,1)]*2+[(9,1,9,1),(9,1,9,1)]
    m=make(xs,cs,(3,1,0,2))
    v,p=memberships(m,F(1000000),F(1000000))
    for b in BILLS:
        need((v[b+"_raw"],v[b+"_floor"],v[b+"_price"])==({0,1,2},{0,1},{0,1}),"equality/frontier/price")
    need(p==3,"inclusive threshold")
    bad={k:set(keys) for k,keys in v.items()};bad["literal_price"].remove(1)
    expect_failure(lambda:compare({"toy":v},{"toy":bad}),"missing in Keys.csv")
    expect_failure(lambda:m.add(1,xs[1],cs[1]),"duplicate")
    # The two interval ends are misses, the interior value passes.
    a=make([(1,1)],[(1,0,1,0)],(0,))
    expect_failure(lambda:ranked(a,F(999,1000),F(1001,1000)),"uncertain one-ppm")
    c=make([(1,1),(2,2)],[(1,0,1,0)]*2,(1,0))
    expect_failure(lambda:ranked(c,F(5,4),F(7,4)),"uncertain raw order")
    no,npass=memberships(c,F(3),F(3))
    need(npass==0 and all(not no[b+"_price"] for b in BILLS),"no-passer control")
    # These ties can occur off-panel and must retain both powers.
    need(choices(lambda x:abs(x-F(7,2)))=={8,9},"nearest clock tie")
    need(choices(lambda q:abs((q-F(12,5))*(5*F(12,5)-4*q)))=={8},"zero leading term")
    need(cuts(F(3),F(12,5))["exact_leading"]==RECT-{88},"leading indexing")
    need(cuts(F(47,16),F(12,5))["abstain"]==set(),"absent-clock abstention")
    print("RECOUNT_CONTROLS_OK omitted tied winner, duplicate key, ambiguous interval, no passer, tied clock")


def emit(path,rows,write):
    buf=io.StringIO(newline="")
    w=csv.DictWriter(buf,fieldnames=list(rows[0]),lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    data=buf.getvalue().encode("ascii")
    if write:
        with path.open('xb') as stream:
            stream.write(data)
    need(path.read_bytes()==data,"changed report "+path.name)


def run(study,write):
    panel,refs=inputs(study)
    menus=data(study,panel)
    actual={};trips=[]
    for t in sorted(panel):
        try:
            views,count=memberships(menus.pop(t),*refs[t])
        except ValueError as ex:
            raise ValueError(f"{t}: {ex}") from ex
        actual[t]=views
        _,m,n,*_=panel[t]
        trips.extend(losses(t,1+m,1-n,views,count))
    groups=totals(trips)
    # Only after finishing all independent decisions, read the comparison oracle.
    check_keys(study,actual)
    for name,rows in (("Trips.csv",trips),("Totals.csv",groups)):
        emit(HERE/name,rows,write)
    for r in groups:
        print(r["clock_match"],r["rule"],"removed",r["removed"],"front keys/trips",
              r["unique_front_lost"],r["trip_front_loss"],"price keys/trips",
              r["unique_price_lost"],r["trip_price_loss"],"no passer",r["no_passer"])
    print("RECOUNT_OK 36 trips 460800 paired rows 216 sets 216 trip-rule rows")


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--study",type=Path,default=HERE.parent)
    ap.add_argument("--controls",action="store_true",help="synthetic checks only, no study files opened")
    ap.add_argument("--write",action="store_true",help="write verified Trips.csv and Totals.csv inside Recount")
    args=ap.parse_args()
    controls()
    if not args.controls:
        run(args.study,args.write)


if __name__=="__main__":main()
