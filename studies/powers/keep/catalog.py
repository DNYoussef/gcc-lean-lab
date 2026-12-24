"""Reconcile the frozen vetoes with all six exact lists and reprice survivors."""
from collections import defaultdict
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import sys, csv, gzip, io, itertools

HERE = Path(__file__).resolve().parent
RULES = ('delete','exact_leading','nearest_leading','nearest_state','nearest_row','abstain')
TAGS = ('literal','reduced')
BLOCK = set(range(86,90)) | set(range(96,100))


def verify(value, reason):
    if not value:
        raise ValueError(reason)


def read(name):
    with (HERE/name).open(encoding='ascii',newline='') as f:
        return list(csv.DictReader(f))


def audit(name,expected):
    raw=(HERE/name).read_bytes()
    verify(sha256(raw).hexdigest()==expected,'changed '+name)
    for line in raw.decode('ascii').splitlines():
        h,file=line.split('  ')
        verify(sha256((HERE/file).read_bytes()).hexdigest()==h,'changed '+file)


def choose(weights,banned):
    paid=[(cost,k) for k,cost in weights.items() if k[0] not in banned]
    low=min((w for w,_ in paid),default=None)
    return low,{k for w,k in paid if w==low}


def keyset(s):
    return set(tuple(map(int,k.split('/'))) for k in s.split())


def display(keys):
    return ' '.join(f'{c:02}/{n}' for c,n in sorted(keys))


def price_table(name,ref,batch):
    lo,hi = ref
    prices=[{},{}]
    count=0
    for i,d in enumerate(batch):
        k=(int(d['chart']),int(d['steps']))
        verify(k==(i//128,1+i%128),'displaced grid')
        # Each computed endpoint must be in [0.999999*y,1.000001*y].
        values = [float(d[b]) for b in TAGS]
        small,large = F(min(values))*1000000,F(max(values))*1000000
        passed = small>=hi*999999 and large<=lo*1000001
        failed = small<lo*999999 or large>hi*1000001
        verify(passed or failed,'uncertain pass')
        if passed:
            count+=1
            for j,b in enumerate(TAGS):
                prices[j][k]=int(d[b+'_ops'])+32*int(d[b+'_size'])
    verify(i==12799 and count>0,name+' incomplete or no passer')
    return prices


def collect():
    refs={d['id']:(F(d['lower']),F(d['upper'])) for d in read('Reference.csv')}
    keys=defaultdict(set)
    for d in read('Keys.csv'):
        keys[d['id'],d['view']].add((int(d['chart']),int(d['steps'])))
    checks={(d['id'],d['rule']):d for d in read('Recount/Trips.csv')}
    rules=read('Vetoes.csv')
    verify(len(checks)==len(rules)==216,'report length')
    seen=set()
    with gzip.open(HERE/'Grid.csv.gz','rt',encoding='ascii',newline='') as stream:
        for name,block in itertools.groupby(csv.DictReader(stream),key=lambda d:d['id']):
            prices=price_table(name,refs[name],block)
            fronts=set.union(*(keys[name,t+'_'+e] for t in TAGS for e in ('raw','floor')))
            for d in rules:
                if name!=d['id']:
                    continue
                j=RULES[int(d['rule'])-1]
                protection=set(map(int,d['protected'].split()))
                banned=set(map(int,d['dropped'].split()))
                verify(protection==BLOCK-banned and banned<=BLOCK,'frozen proposal')
                verify((name,j) not in seen,'repeat')
                seen.add((name,j))
                report=checks[name,j]
                missing={k for k in fronts if k[0] in banned}
                verify(keyset(report['lost_front_keys'])==missing,'frontier loss')
                verify(int(report['removed'])==len(banned)*128,'removal size')
                row=dict(id=name,s=d['s'],r=d['r'],rule=d['rule'],policy=j,
                         kept_in_block=d['protected'],removed=128*len(banned),
                         lost_front=len(missing),lost_charts=' '.join(str(c) for c in sorted({k[0] for k in missing})))
                cost_lost=set()
                for t,w in zip(TAGS,prices):
                    before,old=choose(w,set())
                    after,new=choose(w,banned)
                    verify(old==keys[name,t+'_price'],'price identities')
                    verify(before is not None and after is not None and before<=after,'surviving pass')
                    cost_lost |= old-new
                    row.update({t+'_before':before,t+'_best':display(old),t+'_after':after,t+'_now':display(new)})
                verify(keyset(report['lost_price_keys'])==cost_lost,'price loss')
                row['lost_best']=display(cost_lost)
                yield row
    verify(seen==checks.keys(),'case set')

def main():
    verify(sys.argv[1:] in ([],['--write']),'unexpected arguments')
    audit('Before.sha256','175844afb9f8d7d252b689cb43dba8c863d5c619cdf8282a0eca507367e5f426')
    audit('Results.sha256','4ef3831872a8361a1fdf0d34bc5353f52336d8578f38fcb236db755676ebb50c')
    demo={(99,1):4,(3,7):4,(1,1):5}
    verify(choose(demo,{99})==(4,{(3,7)}) and choose(demo,{99,3})==(5,{(1,1)}),'tied deletion')
    verify(choose(demo,{99})[1]!=choose(demo,set())[1], 'missing tie undetected')
    data=list(collect())
    for n,label in enumerate(RULES,1):
        g=[r for r in data if r['policy']==label]
        print(n,label,'removed',sum(r['removed'] for r in g),
              'lost frontier / winner trips',sum(r['lost_front']>0 for r in g),sum(bool(r['lost_best']) for r in g),
              'cost increases',*(sum(r[t+'_before']<r[t+'_after'] for r in g) for t in TAGS))
    f=io.StringIO(newline='')
    w=csv.DictWriter(f,fieldnames=data[0].keys(),lineterminator='\n')
    w.writeheader()
    w.writerows(data)
    path=HERE/'Atlas.csv'
    if sys.argv[1:]:
        with path.open('xb') as out:
            out.write(f.getvalue().encode('ascii'))
    verify(path.read_bytes()==f.getvalue().encode('ascii'),'saved atlas changed')
    print('K_ATLAS_OK 216 veto comparisons and 432 before-after prices')


if __name__=='__main__':
    main()
