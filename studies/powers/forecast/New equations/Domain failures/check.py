"""Trace the original two kernels on the 23 empty trial rows and certify their signs."""
import argparse
import csv
from collections import Counter
from fractions import Fraction as F
import hashlib
import io
import math
from pathlib import Path
import sys
sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
PACK = HERE.parent/"Unseen coefficients"
PINS = {
    "Inputs.csv":"7d228a535a27273045e5d69e71a92c7e5e8e8002b7ee7ffe83c49acd2770d916",
    "Trials.csv":"dcf83f901bc94489ef66ca7618e8f87b1eb571a42c7f21b1a39d5c6a57ca4309",
    "solve.py":"8de11c7cff30c467c6f1196bfe9eab996a41b8565741a6d8922b0fbbfb83b0e1",
    "score.py":"b25526487a0b118d679b7634f9db79238b46fbe3764b8e3b3abf015329dc0568",
    "replay.py":"eea45a397198608ca39a0a7a7c49af8a19e3bd050e1aa82e59a6bfb4fc974268",
    "audit.py":"f67e39fba5a7950f50375d124a1c4dbdcf770423d61cb8ee47b4d10f1447e0c6",
}
GRID = 2**80


def require(test, why):
    if not test:
        raise ValueError(why)


def exact(x):
    x = F(x)
    return x,x


def add(x,y):
    return x[0]+y[0], x[1]+y[1]


def mul(x,y):
    vals = [a*b for a in x for b in y]
    return min(vals),max(vals)


def sub(x,y):
    return x[0]-y[1],x[1]-y[0]


def root_interval(x,e):
    require(x>0,"nonpositive power argument")
    val = x**e.numerator
    q = e.denominator
    num,den = val.numerator*GRID**q,val.denominator
    lo,hi = 0,1
    while hi**q*den<=num:
        hi *= 2
    while hi-lo>1:
        mid = (lo+hi)//2
        if mid**q*den<=num:
            lo = mid
        else:
            hi = mid
    require(lo**q*den<=num<hi**q*den,"bad root certificate")
    return F(lo,GRID),F(lo+(lo**q*den!=num),GRID)


def power(v,e):
    l,h = v if e>=0 else reversed(v)
    return root_interval(l,e)[0],root_interval(h,e)[1]


def exact_exit(d,p,q):
    a,b,y0=(exact(d[k]) for k in ("a","b","y0"))
    k,m,n=(d[z] for z in ("k","m","n"))
    r = 1-n
    require(r and 1+m,"logarithmic physical case outside this grid")
    B = add(power(y0,r),mul(exact(r*k/(1+m)),sub(power(b,1+m),power(a,1+m))))
    require(min(B[0],power(y0,r)[0])>0,"physical solution crosses boundary")
    v,u = power(a,p),power(y0,q)
    h = sub(power(b,p),v)
    def slope(t,z):
        return mul(exact(k*q/p),mul(power(t,(1+m)/p-1),power(z,1-r/q)))
    mid = add(u,mul(mul(exact(F(1,2)),h),slope(v,u)))
    half = add(v,mul(exact(F(1,2)),h))
    require(min(v[0],half[0],power(b,p)[0])>0,"clock left chart")
    if mid[1]<0:
        return "midpoint",mid
    require(mid[0]>0,"midpoint sign unresolved")
    end = add(u,mul(h,slope(half,mid)))
    if end[1]<0:
        return "update",end
    require(end[0]>0,"update sign unresolved")
    return "valid",end


def kernel_exit(solve,d,t,s,steps):
    data = {k:float(v) for k,v in d.items()}
    score,replay=solve.score,solve.replay
    p,q=score.POWERS[t],score.POWERS[s]
    body,use_time=solve.compile_body(*(d[k] for k in ("k","m","n")),t,s)
    events=[]
    reduced_calls=0
    def watch(frame,event,arg):
        nonlocal reduced_calls
        if event=="call" and frame.f_code is body.__code__:
            reduced_calls+=1
        if event=="exception" and frame.f_code is score.inverse.__code__:
            require(str(arg[1])=="outside power chart","unexpected literal exception")
            require(frame.f_locals["p"]==q,"literal failed clock inverse")
            origin=frame.f_back.f_code.co_name
            events.append(("literal","midpoint" if origin=="slope" else "update",
                           frame.f_locals["u"]))
        if event=="exception" and frame.f_code is replay.reduced.__code__:
            message=str(arg[1])
            require(message in ("invalid stage","invalid endpoint"),"unexpected reduced exception")
            mid = message=="invalid stage"
            if mid:
                require("mid" in frame.f_locals and ("half" in frame.f_locals) and
                        (not use_time or frame.f_locals["half"]>0), "reduced time guard")
            events.append(("reduced","midpoint" if mid else "update",
                           frame.f_locals["mid" if mid else "u"]))
        return watch
    sys.settrace(watch)
    try:
        z,calls=score.evaluate(data,t,s,steps)
        w=replay.reduced(data,p,q,float(1/F(s)),steps,body,use_time)
    finally:
        sys.settrace(None)
    if z is not None or w is not None:
        require(z is not None and w is not None and not events,"kernels disagree on validity")
        return None
    require(len(events)==2 and events[0][0]=="literal" and events[1][0]=="reduced",
            "missing kernel trace")
    (unused,lstage,lvalue),(unused,rstage,rvalue)=events
    require(lstage==rstage and lvalue<0 and rvalue<0,"guard mismatch")
    require(calls==reduced_calls==(1 if lstage=="midpoint" else 2),"slope counts")
    return lstage,lvalue,rvalue,calls,reduced_calls

def verify(write):
    for name,digest in PINS.items():
        require(hashlib.sha256((PACK/name).read_bytes()).hexdigest()==digest,name+" changed")
    sys.path.insert(0,str(PACK))
    import solve
    toy=dict(k=F(-5),m=F(0),n=F(2),a=F(1),b=F(3,2),y0=F(1))
    require(kernel_exit(solve,toy,"1","1",1)[0]=="midpoint" and
            exact_exit(toy,F(1),F(1))[0]=="midpoint","midpoint exit control")
    safe=dict(toy,k=F(1,4))
    require(kernel_exit(solve,safe,"1","1",1) is None and
            exact_exit(safe,F(1),F(1))[0]=="valid","valid control")
    try:
        exact_exit(dict(toy,k=F(3)),F(1),F(1))
    except ValueError as exc:
        require("physical solution" in str(exc),"wrong physical-pole control")
    else:
        raise ValueError("genuine pole was missed")
    with (PACK/"Inputs.csv").open() as f:
        cases = {r["id"]:{k:F(r[k]) for k in ("k","m","n","a","b","y0")}
                 for r in csv.DictReader(f)}
    buf=io.StringIO()
    out=csv.writer(buf,lineterminator="\n")
    out.writerow("id chart time state steps first_exit literal_state_hex reduced_state_hex exact_lower_nano exact_upper_nano literal_calls reduced_calls".split())
    tally,chart_counts=Counter(),Counter()
    tasks=set()
    cap=F(10**9)
    nearest=None
    with (PACK/"Trials.csv").open() as f:
        for row in csv.DictReader(f):
            n=int(row["steps"])
            tally["paired"]+=1
            tally["planned_steps"]+=n
            if row["literal"] and row["reduced"]:
                tally["nonempty_kernel_calls"]+=2*n
                continue
            require(not row["literal"] and not row["reduced"] and row["passed"]=="0" and n==1,
                    "unexpected empty pattern")
            task=row["id"]
            chart=int(row["chart"])
            t,s=solve.AXES[chart]
            d=cases[task]
            exit_kind,l,r,lc,rc=kernel_exit(solve,d,t,s,n)
            actual,enclosure=exact_exit(d,F(t),F(s))
            require(actual==exit_kind,"exact arithmetic disagrees")
            low=math.floor(enclosure[0]*cap)
            high=math.ceil(enclosure[1]*cap)
            require(high<0,"rounded sign enclosure lost")
            nearest=max(nearest or (high,task,chart),(high,task,chart))
            out.writerow((task,chart,t,s,n,actual,l.hex(),r.hex(),low,high,lc,rc))
            tasks.add(task)
            chart_counts[chart]+=1
            tally[actual]+=1
            tally["literal_empty_calls"]+=lc
            tally["reduced_empty_calls"]+=rc
    require(tally["midpoint"]+tally["update"]==23,"missing empty trial")
    result=buf.getvalue().encode("ascii")
    path=HERE/"Failures.csv"
    if write:
        path.write_bytes(result)
    else:
        require(path.read_bytes()==result,"trace file differs")
    print("PAIRED_TRIALS",tally["paired"],"REQUESTED_STEPS_PER_KERNEL",tally["planned_steps"])
    print("EMPTY_PAIRS",sum(chart_counts.values()),"TASKS",len(tasks),"CHART_COUNTS",dict(sorted(chart_counts.items())))
    print("MIDPOINT",tally["midpoint"],"UPDATE",tally["update"],
          "EXACT_SIGN_NEAREST_ZERO_UPPER_NANO",*nearest)
    print("EMPTY_CALLS_LITERAL_REDUCED",tally["literal_empty_calls"],tally["reduced_empty_calls"])
    print("TOTAL_CALLS_LITERAL_REDUCED",*(tally["nonempty_kernel_calls"]+tally[k]
          for k in ("literal_empty_calls","reduced_empty_calls")))
    print("PHYSICAL_POLE_VALID_AND_MIDPOINT_CONTROLS_OK")
    print("ALL_EMPTY_CAUSES_VERIFIED")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    verify(parser.parse_args().write)
