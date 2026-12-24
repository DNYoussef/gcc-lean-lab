"""Read logged paired returns. Rebuild all-count optima and raw Pareto tests without solving."""
import argparse,csv,hashlib,io,itertools,json,math,runpy
from collections import Counter,defaultdict
from fractions import Fraction as Q
from pathlib import Path
HERE=Path(__file__).resolve().parent
V=HERE.parent/"More clocks"
U=HERE.parent/"Unseen reference"
AXIS=[None if x=="log" else Q(x) for x in "-2 -1 -1/2 log 1/2 1 3/2 2 3 4".split()]
CHART=list(itertools.product(AXIS,repeat=2))
BILLS=("literal","reduced")
ARMS=("baseline","extension")


def check(v,msg):
    if not v: raise ValueError(msg)


def read(p):
    with p.open(encoding="ascii",newline="") as stream:return list(csv.DictReader(stream))


def decode(c): return c["chart"],c["steps"]


def string(keys):
    return " ".join(f"{c}/{n}" for c,n in sorted(keys))


def prices(d):
    k,s,b=d["k"],1+d["m"],d["n"]-1
    lines={m:[] for m in BILLS}
    for p,q in CHART:
        change_t=p!=1;change_y=q!=1
        lit_size=(5 if p is None else 8 if change_t else 0)+(5 if q is None else 9 if change_y else 0)
        lines["literal"].append((5,44-6*(p is None)-7*(q is None),lit_size))
        exps=[a for a in (s/p-1 if p else 0,1+b/q if q else 0) if a]
        logs=[a for a in (s if p is None else 0,b if q is None else 0) if a]
        const=k*(q or 1)/(p or 1)
        factors=int(const!=1)+len(exps)+bool(logs)
        body=max(0,factors-1)+sum(e!=1 for e in exps)
        if logs:body+=len(logs)+sum(z!=1 for z in logs)
        size=body+change_t+2*change_y
        lines["reduced"].append((2+2*(change_t+change_y),10+2*body-5*(p==s),size))
    return lines


def coord(lines,choice):
    c,n=choice
    a,m,z=lines[c]
    return a+m*n,z


def bill(lines,choice):
    w,s=coord(lines,choice)
    return w+32*s


def best(lines,rows):
    passing=[key for key,(err,f) in rows.items() if f]
    low=min(bill(lines,k) for k in passing)
    return low,{k for k in passing if bill(lines,k)==low}


def first_pass(chart,rows,must=False):
    ns=[n for (c,n),(_,f) in rows.items() if f and c==chart]
    if not ns:
        check(not must,"no forced first pass")
        return None
    low=min(ns)
    if must:check(all((chart,n) in rows and not rows[chart,n][1] for n in range(1,low)),"forced first pass unresolved")
    return low


def coverage(lines,rows,optimum):
    ok={}
    for (c,n),(_,passed) in rows.items():
        if passed:ok[c]=min(n,ok.get(c,n))
    covered=set()
    for c,(a,m,s) in enumerate(lines):
        check(m>0,"nonpositive marginal work")
        bound=(optimum-a-32*s)//m
        if c in ok:bound=min(bound,ok[c])
        for n in range(1,bound+1):
            k=c,n
            check(k in rows,"missing competitive count")
            covered.add(k)
    return covered


def rawcmp(a,b,lo,hi):
    # Divide by the same positive physical truth, so only absolute distances matter.
    if a==b:return 0
    cutoffs=[lo,hi]
    for x in (a,b):
        switch=(x[0]+x[1])/2
        if lo<switch<hi:cutoffs.append(switch)
    delta=[max(x-a[0],a[1]-x)-max(x-b[0],b[1]-x) for x in cutoffs]
    if min(delta)>0:return 1
    if max(delta)<0:return -1
    if all(z==0 for z in delta):return 0
    raise ValueError("physical enclosure does not certify relative-error order")


def alternatives(lines,rows,k,lo,hi):
    ew,es=coord(lines,k); target=rows[k][0]
    check(target is not None,"invalid nominee needs separate verdict")
    dominates=[]; equals=[];checked=set()
    for c,(a,m,s) in enumerate(lines):
        if s>es:continue
        for n in range(1,(ew-a)//m+1):
            v=c,n
            if v==k:continue
            check(v in rows,"missing raw competitor")
            checked.add(v)
            other=rows[v][0]
            if other is None:continue
            rank=rawcmp(other,target,lo,hi)
            if rank>0:continue
            if rank==0 and coord(lines,v)==(ew,es):equals.append(v)
            else:dominates.append(v)
    verdict="dominated" if dominates else "alias" if equals else "strict"
    return verdict,set(dominates),set(equals),checked


def controls():
    b=[(0,2,0),(0,2,0)]
    a=(Q(3,2),Q(3,2))
    subset={(0,1):(a,True)}
    try: coverage(b,subset,2)
    except ValueError as exc:check(str(exc)=="missing competitive count","wrong cost control")
    else:raise ValueError("unobserved tied minimum accepted")
    full={**subset,(1,1):((Q(1,2),Q(1,2)),False)}
    check(alternatives(b,full,(0,1),Q(1),Q(1))[0]=="alias","mirror-image alias lost")
    full[1,1]=((Q(1),Q(1)),True)
    check(alternatives(b,full,(0,1),Q(1),Q(1))[0]=="dominated","strict improvement missed")
    try:alternatives(b,subset,(0,1),Q(1),Q(1))
    except ValueError as exc:check(str(exc)=="missing raw competitor","wrong raw control")
    else:raise ValueError("unobserved raw rival accepted")
    print("COST_TIE_RAW_ALIAS_DOMINANCE_AND_MISSING_CONTROLS_OK")


def run(write):
    controls()
    oracle=runpy.run_path(str(U/"oracle.py"))
    trialcheck=runpy.run_path(str(U/"check_trials.py"))
    pins=dict((p,sha) for sha,p in (line.split("  ",1) for line in (V/"Frozen.txt").read_text().splitlines()))
    for f in ("Inputs.csv","Predictions.json"):
        check(hashlib.sha256((V/f).read_bytes()).hexdigest()==pins[f],"unfrozen inputs or predictions")
    for fname,h in (("Trials.csv","f69ea7e16314be1a99fc48eac2c62a44d98f34fa2e9fb4a51561af857e38c8fd"),("Comparison.csv","1b5aedb231ec321ea85ec0d60d3862866d9c88dac8a7a905157e964676aa5c03")):
        check(hashlib.sha256((V/fname).read_bytes()).hexdigest()==h,"unrecognized outcome "+fname)
    reports=read(V/"Comparison.csv")
    reported={(r["id"],r["method"],r["bill"]):r for r in reports}
    check(len(reports)==len(reported)==384,"reported set size")
    data=read(V/"Inputs.csv")
    expected=[f"V{k:03}" for k in range(1,97)]
    check([r["id"] for r in data]==expected,"V task coverage")
    preds=json.loads((V/"Predictions.json").read_bytes())
    check(set(preds)==set(expected),"V prediction coverage")
    refs={}
    for r in data:
        lo,hi,branch=oracle["endpoint"](*(Q(r[t]) for t in ("k","m","n","a","b","y0")))
        refs[r["id"]]=(lo,hi,trialcheck["band"](lo,hi))
    records=defaultdict(dict)
    phased=Counter();phase_keys=defaultdict(dict);true_state_gaps=Counter()
    for r in read(V/"Trials.csv"):
        task,c,n=r["id"],int(r["chart"]),int(r["steps"])
        check(task in refs and 0<=c<100 and 1<=n<=10000 and (c,n) not in records[task],"invalid trial identity")
        e=[float(z) for z in (r["literal"],r["reduced"]) if z]
        check(all(z>0 and math.isfinite(z) for z in e),"malformed endpoint")
        bandlo,bandhi=refs[task][2]
        flag=len(e)==2 and all(bandlo<=z<=bandhi for z in e)
        check(r["passed"]==str(int(flag)),"physical status differs")
        pair=(Q(min(e)),Q(max(e))) if len(e)==2 else None
        records[task][c,n]=pair,flag
        phased[r["phase"]]+=1;phase_keys[task][c,n]=r["phase"]
    check(sum(phased.values())<=4000000 and set(records)==set(expected),"paid budget or task coverage")
    outcomes=[]; minima=[]; tally=Counter(); charges=Counter(); before_raw=set()
    for r in data:
        task=r["id"];lo,hi,_=refs[task]
        rows=records[task]; f=preds[task]
        lines=prices({k:Q(r[k]) for k in ("k","m","n")})
        forced_keys=set();raw_keys=set()
        for c in {55}|{z["chart"] for a in ARMS for z in f[a]["candidates"]}:
            first=first_pass(c,rows,True)
            before_raw.update((task,c,j) for j in range(1,first+1));forced_keys.update((c,j) for j in range(1,first+1))
        for arm in ARMS:
            for cand in f[arm]["candidates"]:
                k=decode(cand);check(k in rows,"unpaid proposed count");before_raw.add((task,*k));forced_keys.add(k)
                for m in BILLS:check(bill(lines[m],k)==cand[m],"candidate charge")
        for m in BILLS:
            low,win=best(lines[m],rows)
            seen=coverage(lines[m],rows,low)
            if task=="V016" and m=="literal":
                check(win=={(7,2),(49,2)},"unexpected tied case")
                missing=dict(rows);del missing[49,2]
                try:coverage(lines[m],missing,low)
                except ValueError as exc:check(str(exc)=="missing competitive count","wrong omitted tie rejection")
                else:raise ValueError("missing V016 tied winner accepted")
                print("OMITTED_REAL_V016_TIE_REJECTED")
            before_raw.update((task,*z) for z in seen)
            for c,n in win:check(first_pass(c,rows,True)==n,"winner first pass")
            minima.append([task,m,low,string(win),len(seen)])
            for arm in ARMS:
                cand=f[arm][m]
                if cand is None:
                    outcomes.append([task,arm,m,"","","",low,0,0,"abstain",0,0,0,"",""]); continue
                report=reported[task,arm,m]
                k=decode(cand); cost=bill(lines[m],k)
                passed=rows[k][1]; hit=k in win
                if rows[k][0] is None: status,dom,alias,checked="invalid",set(),set(),set()
                else: status,dom,alias,checked=alternatives(lines[m],rows,k,lo,hi)
                raw_keys.update(checked)
                rep=f[arm]["candidates"];charts={z["chart"] for z in rep};clocks={c//10 for c in charts}
                states={c%10 for c in charts}
                pair_possible=any(c in charts for c,n in win)
                state_possible=any(c%10 in states for c,n in win)
                true_state_gaps[arm,m]+=state_possible!=pair_possible
                witness=min(dom|alias,key=lambda z:(bill(lines[m],z),*z)) if dom or alias else None
                expected_report=dict(proposals=len(rep),clocks=len(clocks),pick=string([k]),price=cost,
                    minimum=low,pass_=int(passed),hit=int(hit),winners=string(win),strict=int(status=="strict"),
                    witness=string([witness]) if witness else "",state_possible=int(pair_possible),
                    clock_possible=int(any(c//10 in clocks for c,n in win)),ordinary_steps=first_pass(55,rows,True),
                    first_counts=string({(c,first_pass(c,rows,True)) for c in charts}))
                expected_report["pass"]=expected_report.pop("pass_")
                expected_report["ordinary"]=bill(lines[m],(55,expected_report["ordinary_steps"]))
                for field,value in expected_report.items():
                    check(str(value)==report[field],"Comparison.csv mismatch "+str((task,arm,m,field)))
                outcomes.append([task,arm,m,*k,cost,low,int(passed),int(hit),status,len(dom),len(alias),len(checked),
                                 string(sorted(dom)[:1]),string(sorted(alias)[:1])])
                tally[arm,m,"pass"]+=passed;tally[arm,m,"hit"]+=hit;tally[arm,m,status]+=1
                charges[arm,m]+=len(checked)
        pre={k for k,ph in phase_keys[task].items() if ph!="raw"}
        actual_raw={k for k,ph in phase_keys[task].items() if ph=="raw"}
        check(raw_keys-pre==actual_raw,"raw phase charging")
        visited=set()
        best_so_far={m:float("inf") for m in BILLS}
        def visit(k,phase):
            if k not in visited:
                check(phase_keys[task].get(k)==phase,"uncovered or wrongly charged phase")
                visited.add(k)
                if rows[k][1]:
                    for name in BILLS:best_so_far[name]=min(best_so_far[name],bill(lines[name],k))
            return rows[k][1]
        forced={55}
        for arm in ARMS:
            for cand in f[arm]["candidates"]:
                k=decode(cand);forced.add(k[0]);visit(k,"proposal")
        for c in sorted(forced)+sorted(set(range(100))-forced):
            n=1
            while c in forced or any(bill(lines[m],(c,n))<=best_so_far[m] for m in BILLS):
                if visit((c,n),"first" if c in forced else "price"):break
                n+=1
        check(visited==pre,"inconsistent upfront or price phase indices")
    print("STATE_ONLY_DIFFERENCES",dict(true_state_gaps))
    tables=[("Minima.csv","id bill price tied_keys verified_counts".split(),minima),
        ("Choices.csv","id arm bill chart steps price minimum passed hit raw dominates_pick equal_aliases compared first_dominator first_alias".split(),outcomes)]
    for fname,header,rows in tables:
        out=io.StringIO();writer=csv.writer(out,lineterminator="\n");writer.writerow(header);writer.writerows(rows)
        content=out.getvalue().encode("ascii")
        if write:(HERE/fname).write_bytes(content)
        else:check((HERE/fname).read_bytes()==content,"audit table changed")
    print("PHASES",dict(phased),"UNIQUE_SETTINGS",sum(phased.values()),"UNION_COST_AND_FORCED_KEYS",len(before_raw))
    print("COUNTS",dict(sorted(tally.items())))
    print("RAW_COMPARISONS_INCLUDING_SHARED",dict(charges))
    print("CLOCK_PRICING_REVIEW_OK",len(minima),len(outcomes))


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");args=p.parse_args()
    run(args.record)
