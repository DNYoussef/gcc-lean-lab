"""Price lines, three retained witnesses and constants in the real-error proof."""
import argparse
from fractions import Fraction as F
import gzip
from hashlib import sha256
from itertools import islice
from pathlib import Path
import runpy

T = F(7,192)
TARGETS = [86,87,88,89,96,97,98,99]
# Intercept, increment, size for literal and autonomous-package billing.
LINES = {c:((5,44,17),(6,18,7)) for c in TARGETS}
LINES.update({1:((5,44,17),(6,9,5)), 5:((5,44,8),(4,9,3))})
# Only these V001 rows are used. Both implementations gave the same float.
WITNESSES = [(1,1,"0x1.09ab02b25c563p+0","0.108745"),
             (1,8,"0x1.09ab00d5310ecp+0","0.001688"),
             (5,6,"0x1.09aaf01b796fap+0","0.958949")]


def need(ok, label):
    if not ok:
        raise ValueError(label)


def cost(c, n, bill):
    a, d, s = LINES[c][bill]
    return a+d*n, s


def price(c, n, bill, weight=32):
    w, s = cost(c,n,bill)
    return w+weight*s


def tenth(x):
    # Outward integer bisection for the positive tenth root.
    unit = 10**24
    limit = x.numerator*unit**10
    lo, hi = 0, 2*unit
    need(0 < limit < hi**10*x.denominator, "root domain")
    while lo+1 < hi:
        m = (lo+hi)//2
        if m**10*x.denominator <= limit:
            lo = m
        else:
            hi = m
    return F(lo,unit), F(hi,unit)


def real_interval(c, n):
    # Increasing rescaled time. Chart 01 tracks the reciprocal, 05 the state.
    sign, power = (-1,1) if c==1 else (1,19)
    def advance(z, stage, h):
        a,b = stage
        need(0 < a <= b, "invalid stage")
        low, high = tenth(a**power)[0], tenth(b**power)[1]
        if sign<0:
            low, high = -high, -low
        return z[0]+h*low, z[1]+h*high
    z = (F(1),F(1))
    for _ in range(n):
        mid = advance(z,z,T/(2*n))
        z = advance(z,mid,T/n)
    return (1/z[1],1/z[0]) if c==1 else z


def below(a, b, ppm):
    # Exact endpoint to the ninth power is (640/619)^10.
    r, e = F(640,619)**10, F(ppm)/10**6
    return 0 < r*(1-e)**9 < a**9 <= b**9 < r*(1+e)**9


def original(reader):
    root = reader/"New equations"
    source = root/"Unseen coefficients/audit.py"
    need(sha256(source.read_bytes()).hexdigest() ==
         "f67e39fba5a7950f50375d124a1c4dbdcf770423d61cb8ee47b4d10f1447e0c6","price source")
    fn = runpy.run_path(str(source))["costs"]
    axis = "-2 -1 -1/2 log 1/2 1 3/2 2 3 4".split()
    for c in LINES:
        for n in (0,1,2,6,8,128):
            values = fn(F(1,6),F(-3),F(19,10),(axis[c//10],axis[c%10],n))
            for j, name in enumerate(("literal","autonomous_package")):
                need(values[name]==cost(c,n,j), "cost disagreement")
    with gzip.open(root/"Full V frontier/Cells.csv.gz","rt",encoding="ascii") as f:
        next(f)
        previous = -1
        for c,n,token,_ in WITNESSES:
            i = 128*c+n-1
            r = next(islice(f,i-previous-1,None)).split(",")
            previous = i
            need(r[:5]==["V001",str(i),str(c),str(n),"0"], "wrong selected row")
            for j in (0,1):
                need((int(r[7+j]),int(r[11+j]))==cost(c,n,j), "archived work and size")
            need([float(x).hex() for x in r[5:7]]==[token,token] and r[13]=="1", "selected pair")
    print("PRICE_SOURCE_AND_THREE_ROWS_OK")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reader",type=Path)
    args = p.parse_args()
    if args.reader:
        original(args.reader)
    for c,n,token,ppm in WITNESSES:
        lo,hi = real_interval(c,n)
        value = F(float.fromhex(token))
        need(below(min(lo,value),max(hi,value),ppm), "witness threshold")
        print("WITNESS",c,n,"below",ppm,"ppm",*(price(c,n,b) for b in (0,1)))
    need(not below(value,value,"0.9"), "accepted over-tight chart 05 bound")
    need(not (price(1,1,0)<price(86,1,0)), "accepted false strict literal bill")
    print("REJECTED_TIGHT_BOUND_AND_FALSE_STRICT_PRICE")
    for c in TARGETS:
        for b in (0,1):
            need(LINES[c][b][1]>0 and price(5,6,b)<price(c,1,b), "positive-count price")
            for k,m,first in ((1,1,(1,1)),(1,8,(8,4)),(5,6,(6,3))):
                w,s = cost(k,m,b)
                a,d,z = LINES[c][b]
                need(s<=z and max(1,(w-a+d-1)//d)==first[b], "eligibility")
    floor = F(24,25)
    need(1-T>floor and F(9,800)/floor**2 < F(1,75), "Taylor ordering")
    gap = F(1,75)/floor**2 - F(9,800)*floor
    bound = 10**6*T**3*gap/floor
    need(0 < bound < F(19,100), "Taylor constant")
    print("UNIFORM_CONSTANT",bound,float(bound))
    print("COST_LINES_OK 8 charts 2 bills 3 witnesses")


if __name__=="__main__":
    main()
