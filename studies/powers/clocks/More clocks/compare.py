"""Score pre-recorded clock choices. No run changes a proposal or solver."""
import csv
from fractions import Fraction as F
from hashlib import sha256
import io
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
for d in [ROOT, ROOT.parent/'Unseen coefficients', ROOT.parent/'Second reference']:
    sys.path.insert(0, str(d))
import forecast
import solve as old
import bounds

BILLS = ('literal','reduced')
ARMS = ('baseline', 'extension')
FROZEN = 'b6d475069c50501b85951ccc107d59a4361e3bc220118c1a6087354a5a23b728'
need = old.need


def first_loses(limits, setting):
    """If true, the setting cannot beat either incumbent."""
    return all(x > y for x,y in zip(setting, limits, strict=True))


def evaluate(row, prediction, log, counter):
    task = row['id']
    pars = tuple(F(row[k]) for k in ('k','m','n'))
    data = {k:float(F(row[k])) for k in ('k','m','n','a','b','y0')}
    ref = bounds.endpoint(row)
    need(ref[0] <= old.ref(row,130) <= ref[1], 'reference mismatch')
    charges = {}
    programs = {}
    for i, (time,state) in enumerate(old.AXES):
        body, explicit = old.compile_body(*pars,time,state)
        inv = None if state=='log' else float(1/F(state))
        programs[i] = old.score.POWERS[time], old.score.POWERS[state], inv, body, explicit
        def bill(n):
            raw = old.audit.costs(*pars,(time,state,n))
            return [raw[key] for key in old.MODELS]
        zero, one, two = map(bill, range(3))
        for j,model in enumerate(BILLS):
            w,s = zero[j]
            delta = one[j][0]-w
            need(delta>0 and one[j][1]==s and two[j]==(w+2*delta,s),'linearity')
            charges[i,model]=(w,delta,s)

    def merits(key, model):
        i,n=key
        w,d,s=charges[i,model]
        return w+n*d,s

    def price(key,model):
        w,s=merits(key,model)
        return w+32*s

    def prices(key):
        return tuple(price(key,b) for b in BILLS)

    seen={}
    best=[float('inf')]*2
    def test(key, phase):
        i,n=key
        if key not in seen:
            need(1<=n<=10000 and counter[0]<4000000,'study budget reached')
            counter[0]+=1
            p,q,inv,body,xneeded=programs[i]
            x,_=old.score.evaluate(data,*old.AXES[i],n)
            y=old.replay.reduced(data,p,q,inv,n,body,xneeded)
            values=bounds.decode(x),bounds.decode(y)
            good=bounds.label(ref,values)
            need(good is not None, 'ambiguous result')
            log.writerow([task,i,n,x,y,int(good),phase])
            seen[key]=(values,good)
            if good:
                for j,b in enumerate(BILLS):
                    best[j]=min(best[j],price(key,b))
        return seen[key][1]

    first={}
    choices={}
    forced={55}
    for arm in ARMS:
        record=prediction[arm]
        for c in record['candidates']:
            key=(c['chart'],c['steps'])
            forced.add(key[0])
            need(prices(key)==(c['literal'],c['reduced']),'charge disagreement')
            test(key,'proposal')
        for b in BILLS:
            c=record[b]
            if c:
                choices[arm,b]=(c['chart'],c['steps'])

    for i in sorted(forced)+sorted(set(range(100))-forced):
        n=1
        while i in forced or not first_loses(best,prices((i,n))):
            if test((i,n),'first' if i in forced else 'price'):
                first[i]=n
                break
            n+=1

    opt={}
    for j,b in enumerate(BILLS):
        opt[b]=sorted(key for key in first.items() if price(key,b)==best[j])
        need(opt[b],'no eligible solution')

    # Work, size and accuracy. Even cheaper passing choices can lose
    # on raw accuracy. So this loop must go beyond first passes.
    strict={}
    for (arm,b),key in choices.items():
        w,s=merits(key,b)
        picked=seen[key][0]
        if None in picked:
            strict[arm,b]=(False,'invalid')
            continue
        witnesses=[]
        for i in range(100):
            initial,d,size=charges[i,b]
            if size>s:
                continue
            for n in range(1,(w-initial)//d+1):
                other=(i,n)
                if other==key:
                    continue
                test(other,'raw')
                pair=seen[other][0]
                if None in pair:
                    continue
                rel=bounds.compare(ref,pair,picked)
                need(rel is not None,'raw comparison undecided')
                if rel<=0:
                    witnesses.append((price(other,b),i,n))
        witness=''
        if witnesses:
            _,i,n=min(witnesses)
            witness=f'{i}/{n}'
        strict[arm,b]=(not witnesses,witness)

    def label(keys):
        return ' '.join(f'{i}/{n}' for i,n in keys)

    for j,b in enumerate(BILLS):
        winners=opt[b]
        need(best[j]==price(winners[0],b),'cutoff error')
        for key,(_,ok) in seen.items():
            if ok:
                need(price(key,b)>best[j] or key in winners,'missing winner')
        for i,n in first.items():
            need(seen[i,n][1] and all(not seen[i,h][1] for h in range(1,n)),'prefix')
        for arm in ARMS:
            reps=prediction[arm]['candidates']
            clocks={c['chart']//10 for c in reps}
            charts={c['chart'] for c in reps}
            key=choices.get((arm,b))
            st,defeat=strict.get((arm,b),(False,'abstain'))
            passed=bool(key and seen[key][1])
            winner=key in winners
            yield (task,arm,b,len(reps),len(clocks),label([key]) if key else '',
                   int(passed),int(winner),int(st),defeat,
                   price(key,b) if key else '',best[j],label(winners),
                   int(any(i in charts for i,_ in winners)),
                   int(any(i//10 in clocks for i,_ in winners)),
                   first[55],price((55,first[55]),b),label(sorted((i,first[i]) for i in charts)))


def main(write):
    need(sha256((ROOT/'Frozen.txt').read_bytes()).hexdigest()==FROZEN,'wrong snapshot')
    need(not first_loses((2,3),(2,4)) and not first_loses((3,5),(9,5)) and
         first_loses((3,5),(4,6)),'strict bounds')
    rows,preds=forecast.check()
    trials,result=io.StringIO(),io.StringIO()
    log=csv.writer(trials,lineterminator='\n')
    out=csv.writer(result,lineterminator='\n')
    log.writerow('id chart steps literal reduced passed phase'.split())
    out.writerow(('id method bill proposals clocks pick pass hit strict witness price '
                  'minimum winners state_possible clock_possible ordinary_steps ordinary '
                  'first_counts').split())
    count=[0]
    try:
        for row in rows:
            out.writerows(evaluate(row,preds[row['id']],log,count))
            if int(row['id'][1:])%16==0:
                print(row['id'],count[0],flush=True)
    except Exception:
        if write:
            with (ROOT/'Incomplete.csv').open('xb') as f:
                f.write(trials.getvalue().encode('ascii'))
        raise
    paths=[(ROOT/'Trials.csv',trials),(ROOT/'Comparison.csv',result)]
    if write:
        need(not any(p.exists() for p,_ in paths),'outputs present')
    for path,buf in paths:
        data=buf.getvalue().encode('ascii')
        if write:
            with path.open('xb') as f:
                f.write(data)
        need(data==path.read_bytes(),'stored result differs')
        print(path.name,sha256(data).hexdigest())
    print('CLOCK_EXPERIMENT_OK',len(rows),count[0])


if __name__=='__main__':
    need(sys.argv[1:] in ([],['--record']),'arguments')
    main(bool(sys.argv[1:]))
