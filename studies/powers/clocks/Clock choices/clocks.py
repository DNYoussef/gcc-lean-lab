"""Input-only proposals. No solver, outcomes or optimizer."""
from decimal import Decimal as D, Context, localcontext, getcontext
from fractions import Fraction as F
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path

HERE = Path(__file__).resolve().parent
U = HERE.parent / "Unseen coefficients"


def load(name):
    spec = spec_from_file_location(name, U / (name + ".py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


recipe, audit = load("recipe"), load("audit")
axes = tuple(F(0 if t == "log" else t) for t in recipe.AXES)
bills = ("literal", "reduced")


def decision(rows, reason=""):
    out = dict(status="abstain" if reason else "ok", reason=reason,
               candidates=rows, ties={})
    for bill in bills:
        best = None if reason else recipe.choose(rows, bill)
        out[bill] = best
        out["ties"][bill] = [] if reason else sorted(
            c["chart"] for c in rows if c[bill] == best[bill])
    return out


def dec(v):
    return D(v.numerator) / D(v.denominator)


def power(x, e):
    return x**dec(e) if e else D(1)


def nonzero(x, scale, label):
    if not x.is_finite() or abs(x) <= abs(scale)*D(10)**(-getcontext().prec//2):
        raise ArithmeticError("unresolved " + label)
    return x


def counts(lead):
    root = (abs(lead)*1000000).sqrt()
    nonzero(root-root.to_integral_value(), root, "count boundary")
    return max(1, recipe.ceil_root(abs(F(lead))*1000000, 2))


def extend(args, base, digits):
    k,m,n,a,b,y = args
    s,r = m+1,1-n
    rows = list(base)
    with localcontext(Context(prec=digits)):
        K,A,B,Y,R = map(dec,(k,a,b,y,r))

        def area(j):
            if not j:
                return nonzero((B/A).ln(),1,"log travel")
            u,v = power(A,j),power(B,j)
            return nonzero(v-u,max(u,v),"travel") / dec(j)

        w0 = power(Y,r)
        shift = R*K*area(s)
        w1 = nonzero(w0+shift,w0,"branch")
        if w1 <= 0:
            raise ArithmeticError("invalid branch")

        def stage(p,q,steps):
            # First midpoint power coordinate divided by initial coordinate.
            if q:
                change = dec(q)*K*area(p)*power(A,s-p)/(2*steps*w0)
                if nonzero(1+change,1,"first half step") <= 0:
                    raise ArithmeticError("inadmissible first half step")

        for c in base:
            stage(s,axes[c["chart"]%10],c["steps"])
        for p in dict.fromkeys((F(0),s/2)):
            if p == s or p not in axes:
                continue
            h,d = area(p),s-p
            j0 = K*area(s-2*p)
            if not r:
                j1,j2 = K**2*area(2*d),K**3*area(3*s-2*p)
            else:
                log_ratio = nonzero((w1/w0).ln(),1,"log ratio")
                if p:
                    j1 = K/R*log_ratio
                else:
                    c0 = w0 - R*K/dec(s)*power(A,s)
                    j1 = dec(s)/R**2*nonzero(shift-c0*log_ratio,shift,"J1")
                delta = K**2*(power(B,2*d)/w1-power(A,2*d)/w0)
                j2 = nonzero(2*dec(d)*j1-delta,2*dec(d)*j1,"J2")/R
            for c in base:
                i = c["chart"]%10
                q = axes[i]
                if p and q == r:
                    steps,degree,lead = 1,"exact","0"
                else:
                    terms = (dec(d*(s-2*p))*j0,dec(6*d*(q-r))*j1,
                             dec((q-r)*(4*q-5*r))*j2)
                    total = nonzero(sum(terms),sum(map(abs,terms)),"leading coefficient")
                    value = -h*h*total/(24*w1)
                    steps,degree,lead = counts(value),"2",format(value,".24g")
                stage(p,q,steps)
                t = recipe.AXES[axes.index(p)]
                charges = audit.costs(k,m,n,(t,c["state"],steps))
                def price(name):
                    work,size = charges[name]
                    return work + 32*size
                rows.append(dict(time=t,state=c["state"],chart=10*axes.index(p)+i,
                                 steps=steps,degree=degree,lead=lead,
                                 literal=price("literal"),reduced=price("autonomous_package")))
    return rows


def predict(row):
    args = tuple(recipe.rational(row[f]) for f in ("k","m","n","a","b","y0"))
    frozen = recipe.propose(*args)
    base = frozen["candidates"]
    baseline = decision(base,frozen.get("reason",""))
    extension = baseline
    if base and args[0] and args[3] != args[4]:
        try:
            rows = extend(args,base,80)
            if rows != extend(args,base,140):
                raise ArithmeticError("precision disagreement")
            extension = decision(rows)
        except ArithmeticError as err:
            extension = decision(list(base),str(err) or "arithmetic range")
    return dict(id=row["id"],baseline=baseline,extension=extension)
