"""Pure proposal for y' = k*x^m*y^n. No data, solver, or fitted parameters."""
from decimal import Decimal, Context, localcontext, DecimalException
from fractions import Fraction as F
from math import isqrt, isfinite

AXES = tuple("-2 -1 -1/2 log 1/2 1 3/2 2 3 4".split())


def rational(v):
    if type(v) not in (int, str, F):
        raise TypeError("Use int, Fraction or an exact rational string")
    return F(v)


def leading(r):
    def rank(label):
        q = F(0 if label == "log" else label)
        return abs((q-r)*(5*r-4*q)), label != "1"
    return min(AXES, key=rank)


def ceil_root(value, degree):
    # Compare integer powers against the ceiling of the rational radicand.
    target = -(-value.numerator // value.denominator)
    if degree == 2:
        return isqrt(target-1)+1 if target else 0
    lo, hi = 0, 1 << ((target.bit_length()+degree-1)//degree)
    while lo < hi:
        mid = (lo+hi)//2
        if mid**degree < target:
            lo = mid+1
        else:
            hi = mid
    return lo


def exact_power(x, e):
    if x == 1 or e == 0:
        return F(1)
    d = e.denominator
    if d > max(x.numerator.bit_length(), x.denominator.bit_length()):
        return None
    u,v = ceil_root(F(x.numerator),d), ceil_root(F(x.denominator),d)
    if u**d != x.numerator or v**d != x.denominator:
        return None
    if abs(e.numerator)*max(u.bit_length(), v.bit_length()) > 100000:
        return None
    return F(u,v)**e.numerator


def drive(k,p,r,a,b,y0,digits):
    if not k or a == b:
        return F(0), True
    w = exact_power(y0,r)
    if p:
        x,y = exact_power(a,p),exact_power(b,p)
        if w is not None and x is not None and y is not None:
            return k*(y-x)/p/w, True
    def dec(x):
        return Decimal(x.numerator)/Decimal(x.denominator)
    with localcontext(Context(prec=digits)):
        # Keep the signed small difference before evaluating log or exp.
        delta = dec((b-a)/a)
        if abs(delta) < Decimal(10)**(-digits//2):
            raise ArithmeticError("unresolved time increment")
        log_ratio = (1+delta).ln()
        area = log_ratio if not p else dec(a)**dec(p)*((dec(p)*log_ratio).exp()-1)/dec(p)
        z = dec(k)*area/(dec(w) if w is not None else dec(y0)**dec(r))
        if not z or not z.is_finite():
            raise ArithmeticError("unresolved drive")
        return F(z), False


def prices(k,p,r,q,steps):
    # On the rectified clock the canonical slope has no time variable.
    coefficient = k*(q or 1)/(p or 1)
    if q == r:
        body = 0
    elif not q:
        body = 1 + int(-r != 1) + int(coefficient != 1)
    else:
        body = int(r != 0) + int(coefficient != 1)
    size = body + (p != 1) + 2*(q != 1)
    reduced = 2 + 2*((p != 1)+(q != 1)) + steps*(5+2*body) + 32*size
    wrapper = (0 if p==1 else 5 if not p else 8) + (0 if q==1 else 5 if not q else 9)
    literal = 5 + steps*(44-6*(not p)-7*(not q)) + 32*wrapper
    return literal,reduced


def estimate(r,q,z,A):
    if q == r or not z:
        return 1,"exact","0"
    C = (q-r)*(5*r-4*q)/24
    if C:
        lead,degree = C*z**3/A**2,2
    else:
        lead,degree = -r**3*z**4*(1+A)/(1024*A**3),3
    steps = max(1,ceil_root(abs(lead)*1000000,degree))
    try:
        rounded = float(lead)
        if not isfinite(rounded) or not rounded:
            raise OverflowError
        text = format(rounded,".12g")
    except OverflowError:
        with localcontext(Context(prec=12)):
            text = str(Decimal(lead.numerator)/Decimal(lead.denominator))
    return steps,str(degree),text


def choose(rows,model):
    return min(rows,key=lambda c:(c[model],c["steps"],c["chart"]))


def abstain(reason):
    return dict(status="abstain",reason=reason,candidates=[],literal=None,reduced=None)


def propose(k,m,n,a,b,y0=1):
    """Return both price-32 decisions, or an explicit domain/precision abstention."""
    k,m,n,a,b,y0 = map(rational,(k,m,n,a,b,y0))
    if not (1 <= a <= F(3,2) and 1 <= b <= F(3,2)):
        return abstain("endpoints outside [1,3/2]")
    if y0 <= 0:
        return abstain("initial state must be positive")
    p,r = m+1,1-n
    t = str(p) if p else "log"
    if t not in AXES:
        return abstain("time chart absent")
    states = tuple(dict.fromkeys((leading(r),"1")))
    try:
        prev = None
        for digits in (60,100):
            z,exact = drive(k,p,r,a,b,y0,digits)
            A = 1+r*z
            if not exact and abs(A) < F(1,10**25):
                return abstain("unresolved branch near zero")
            if A <= 0:
                return abstain("no finite positive branch")
            rows = []
            for s in states:
                q = F(0 if s=="log" else s)
                steps,degree,lead = estimate(r,q,z,A)
                lit,red = prices(k,p,r,q,steps)
                rows.append(dict(time=t,state=s,chart=10*AXES.index(t)+AXES.index(s),
                                 steps=steps,degree=degree,lead=lead,literal=lit,reduced=red))
            if exact:
                break
            if prev is not None and prev != rows:
                return abstain("unresolved rounding")
            prev = rows
    except (ArithmeticError,DecimalException,OverflowError):
        return abstain("arithmetic range or precision")
    return dict(status="ok",candidates=rows,literal=choose(rows,"literal"),reduced=choose(rows,"reduced"))
