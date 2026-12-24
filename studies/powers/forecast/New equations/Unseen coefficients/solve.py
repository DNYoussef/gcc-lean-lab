"""Score fixed forecasts and close every positive step count under both bills."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import csv, io, math, sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import predict, score, audit, replay

AXES = list(product(score.LABELS, repeat=2))
BILLS = ('literal','reduced')
MODELS = ('literal','autonomous_package')


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def ref(row, prec):
    with localcontext() as ctx:
        ctx.prec=prec
        def dec(key):
            x=F(row[key])
            return D(x.numerator)/D(x.denominator)
        k,m,n,a,b,y=map(dec,'k m n a b y0'.split())
        p,r=m+1,1-n
        z=y**r+r*k*(b**p-a**p)/p
        need(min(a,b,y,z)>0,'physical domain')
        return F(z**(1/r))


def passed(y, truth):
    return y is not None and abs(F.from_float(y)-truth)*10**6<=truth


def cost(lines,j,n):
    return lines[j][0]+lines[j][1]*n


def bills(pars):
    result=[]
    for t,s in AXES:
        pair=[]
        for name in MODELS:
            def price(n):
                w,size=audit.costs(*pars,(t,s,n))[name]
                return w+32*size
            b=price(0)
            m=price(1)-b
            need(m>0 and price(2)==b+2*m,'rate')
            pair.append((b,m))
        result.append(pair)
    return result


# Same simplified evaluator as Step limits. Inputs are the fixed rational grid.
def compile_body(k,m,n,t,s):
    _,_,c,powers,logs=audit.expression(k,m,n,t,s)
    factors=[repr(float(c))] if c!=1 else []
    factors.extend(v if e==1 else f"({v}**({float(e)!r}))" for v,e in powers)
    if logs:
        terms=[v if e==1 else f"({float(e)!r}*{v})" for v,e in logs]
        factors.append("math.exp("+"+".join(terms)+")")
    return eval("lambda v,u: "+("*".join(factors) or "1.0"),{"math":math}),any(v=="v" for v,e in powers+logs)


def solve(row, pred, trials, winners, forecasts, limits):
    name=row['id']
    truths=ref(row,90),ref(row,130)
    need(abs(truths[0]-truths[1])<F(1,10**83),'reference disagreement')
    pars=tuple(F(row[k]) for k in ("k","m","n"))
    data={k:float(F(row[k])) for k in ("k","m","n","a","b","y0")}
    rates=bills(pars)
    program={}
    best=[math.inf,math.inf]
    seen={}
    def test(i,n):
        if (i,n) in seen:
            return seen[i,n]
        need(0<n<=10000 and limits[0]<4000000,'budget')
        limits[0]+=1
        limits[1]+=n
        t,s=AXES[i]
        p,q=score.POWERS[t],score.POWERS[s]
        iq=None if s=='log' else float(1/F(s))
        if i not in program:
            program[i]=compile_body(*pars,t,s)
        body,uses=program[i]
        x,_=score.evaluate(data,t,s,n)
        y=replay.reduced(data,p,q,iq,n,body,uses)
        decisions=[]
        for z in (x,y):
            flag=passed(z,truths[0])
            need(flag==passed(z,truths[1]),'unresolved threshold')
            decisions.append(flag)
        ok=all(decisions)
        trials.writerow((name,i,n,x.hex() if x is not None else '',
                         y.hex() if y is not None else '',int(ok)))
        seen[i,n]=ok
        if ok:
            for j in range(2):
                best[j]=min(best[j],cost(rates[i],j,n))
        return ok

    # Force ordinary and both proposals to their first joint pass.
    forced={55}
    for candidate in pred['candidates']:
        i,n=candidate['chart'],candidate['steps']
        need(all(candidate[b]==cost(rates[i],j,n) for j,b in enumerate(BILLS)), 'recipe cost')
        forced.add(i)
        test(i,n)
    first={}
    for i in sorted(forced)+sorted(set(range(100))-forced):
        n=1
        while i in forced or any(cost(rates[i],j,n)<=best[j] for j in range(2)):
            if test(i,n):
                first[i]=n
                break
            n+=1
    for j,b in enumerate(BILLS):
        opts={(i,n) for i,n in first.items() if cost(rates[i],j,n)==best[j]}
        need(bool(opts) and all((i,n) in opts or cost(rates[i],j,n)>best[j]
                               for (i,n),ok in seen.items() if ok),'missing tie')
        for i,n in sorted(opts):
            winners.writerow((name,b,i,n,best[j]))
        forecast=pred[b]
        pick=(forecast["chart"],forecast["steps"]) if forecast else ('','')
        short={c['chart'] for c in pred['candidates']}
        shortprice=min((cost(rates[i],j,first[i]) for i in short),default='')
        qualifies=seen.get(pick,False)
        forecasts.writerow((name,b,*pick,forecast[b] if forecast else '',
                            int(qualifies),int(pick in opts),best[j],len(opts),
                            first[55],cost(rates[55],j,first[55]),shortprice))


def main(write):
    cases,preds=predict.check()
    columns={'Trials':'id chart steps literal reduced passed',
             'Winners':'id bill chart steps price',
             'Forecasts':'id bill chart steps price passed hit minimum ties ordinary_steps ordinary_price shortlist_minimum'}
    outputs={name:io.StringIO() for name in columns}
    writers=[csv.writer(buffer,lineterminator='\n') for buffer in outputs.values()]
    for writer,header in zip(writers,columns.values()):
        writer.writerow(header.split())
    limits=[0,0]
    for row in cases:
        solve(row,preds[row['id']],*writers,limits)
        if int(row['id'][1:])%48==0:
            print(row['id'],limits,flush=True)
    for name,buffer in outputs.items():
        raw=buffer.getvalue().encode('ascii')
        path=HERE/(name+'.csv')
        if write:
            with path.open('xb') as f:
                f.write(raw)
        need(path.read_bytes()==raw,name+' differs')
    print('ALL_PRICES_CHECKED',len(cases),*limits)


if __name__=='__main__':
    need(sys.argv[1:] in ([],['--record']),'arguments')
    main(bool(sys.argv[1:]))
