"""Verify winners, complete cost tails and exact-hit counts using recorded pass bits."""
from pathlib import Path
import csv,sys,math,hashlib
from collections import Counter,defaultdict
sys.path.insert(0,str(Path(__file__).resolve().parent))
from prices import prepare,source,modes,need,price

def trials(tables):
    arms={name:[{} for i in range(100)] for name in tables}
    total=0
    with (source/'Trials.csv').open(encoding='ascii',newline='') as f:
        for r in csv.DictReader(f):
            k,i,n=r['id'],int(r['chart']),int(r['steps'])
            need(k in arms and 0<=i<100 and 1<=n<=10000,'outside plan')
            need(n not in arms[k][i],'duplicate test')
            need(r['passed'] in ('0','1'),'status')
            ok=r['passed']=='1'
            if ok:
                for m in modes:
                    y=float.fromhex(r[m])
                    need(math.isfinite(y) and y>0,'invalid passing result')
            arms[k][i][n]=ok
            total+=1
    need(total<=4000000,'pair cap')
    print('TRIALS',total)
    return arms

def expected(tables):
    given=defaultdict(set)
    with (source/'Winners.csv').open(encoding='ascii',newline='') as f:
        for r in csv.DictReader(f):
            k,m,i,n,w=r['id'],r['bill'],int(r['chart']),int(r['steps']),int(r['price'])
            need(k in tables and m in modes and 0<=i<100 and 1<=n<=10000,'winner outside plan')
            need(price(tables[k][i][m],n)==w,'winner bill')
            need((i,n) not in given[k,m],'duplicate winner')
            given[k,m].add((i,n))
    return given

def first(tests):
    return min((n for n,ok in tests.items() if ok),default=None)

def unseen(tests):
    n=1
    while n in tests:n+=1
    return n

def certify(lines,arms,m):
    known={(i,n):price(lines[i][m],n) for i,t in enumerate(arms) if (n:=first(t)) is not None}
    need(known,'no incumbent')
    best=min(known.values())
    ties={pair for pair in known if known[pair]==best}
    last=0
    for i,tests in enumerate(arms):
        b,v,s=lines[i][m]
        limit=max(0,(best-b-32*s)//v)
        last=max(last,limit)
        need(v>0 and price(lines[i][m],limit+1)>best,'bound')
        need(not limit or price(lines[i][m],limit)<=best,'off by one')
        # A chart need only be tested through first pass or inclusive cutoff.
        hit=first(tests)
        need(unseen(tests)>min(limit,hit or limit),('unsettled',m,i,limit,hit,unseen(tests)))
    return best,ties,last
def controls():
    toy=[{'literal':(2,2,0)}]*2
    seen=[{1:False,2:True},{1:False,2:True}]
    _,wins,_=certify(toy,seen,'literal')
    need(wins=={(0,2),(1,2)},'lost tie')
    for n in [1,2]:
        incomplete=[seen[0],seen[1].copy()]
        del incomplete[1][n]
        try:certify(toy,incomplete,'literal')
        except ValueError:continue
        raise ValueError('accepted missing cost boundary')
    print('REJECTED missing cheaper test and unseen equal-price competitor')

def check():
    controls()
    tables,pred=prepare()
    data=trials(tables)
    given=expected(tables)
    totals=defaultdict(Counter)
    short=0
    for k,lines in tables.items():
        arms=data[k]
        d=pred[k]
        shortlisted={c['chart'] for c in d['candidates']}
        for c in d['candidates']:
            need(c['steps'] in arms[c['chart']],('missing proposal',k,c))
        for i in shortlisted|{55}:
            n=first(arms[i])
            need(n is not None and unseen(arms[i])>n,('hindsight incomplete',k,i))
            short+=1
        for m in modes:
            c=totals[m]
            best,ties,last=certify(lines,arms,m)
            need(ties==given[k,m],('winner set',k,m,ties,given[k,m]))
            c['tasks']+=1
            c['winning_settings']+=len(ties)
            c['tie_tasks']+=int(len(ties)>1)
            c['max_limit']=max(c['max_limit'],last)
            choice=d[m]
            item=choice['chart'],choice['steps']
            ok=arms[item[0]][item[1]]
            exact=item in ties
            need(not exact or (ok and choice[m]==best),'hit')
            need(not (ok and not exact) or choice[m]>best,'passing price')
            c['exact']+=exact
            c['pass_but_costly']+=ok and not exact
            c['miss']+=not ok
            c['ordinary_hindsight']+=any(i==55 for i,n in ties)
            c['leader_hindsight']+=any(i==d['candidates'][0]['chart'] for i,n in ties)
            c['identity_state_hindsight']+=any(i==d['candidates'][-1]['chart'] for i,n in ties)
            c['either_hindsight']+=any(i in shortlisted for i,n in ties)
    for m,c in totals.items():
        need(c['tasks']==c['exact']+c['miss']+c['pass_but_costly']==192,m)
        print(m,dict(c))
    print('HINDSIGHT',short,'first passes and all earlier tests')
    for name in ('Trials.csv','Winners.csv'):
        with (source/name).open('rb') as f:
            h=hashlib.sha256()
            for block in iter(lambda:f.read(1048576),b''):h.update(block)
        print(h.hexdigest(),name)
    print('UNSEEN_COST_OK 384 complete winner sets, 38400 inclusive cost bounds')
if __name__=='__main__':check()
