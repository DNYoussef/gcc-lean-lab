"""Independent exact-rational enclosure. No dataset is loaded by this module."""
from fractions import Fraction as F
import math

LIMIT = F(1, 10**6)

def need(ok, reason):
    if not ok:
        raise ValueError(reason)

def integer_root(n,d):
    """Floor of n^(1/d). Newton from above, with a checked final bracket."""
    need(n>=0 and d>0,'bad root')
    if n<2 or d==1:
        return n
    x=1<<((n.bit_length()+d-1)//d)
    while True:
        z=((d-1)*x+n//x**(d-1))//d
        if z>=x:
            break
        x=z
    need(x**d<=n<(x+1)**d,'bad integer enclosure')
    return x

def power(v,p,scale):
    need(v>0,'nonpositive power base')
    p=F(p)
    w=v**p.numerator
    d=p.denominator
    z=w.numerator*scale**d
    j=integer_root(z//w.denominator,d)
    h=j+int(j**d*w.denominator!=z)
    need(j**d*w.denominator<=z<=h**d*w.denominator,'root witness')
    return F(j,scale),F(h,scale)

def endpoint(row,digits=100):
    k,m,n,a,b,y=[F(row[name]) for name in ('k','m','n','a','b','y0')]
    s,r=m+1,1-n
    need(s and r,'logarithmic primitive outside scope')
    need(min(a,b,y)>0 and digits>0,'domain')
    scale=10**(digits+16)
    l,h=power(y,r,scale)
    c=k*r/s
    for x,weight in ((b,c),(a,-c)):
        terms=[weight*t for t in power(x,s,scale)]
        l+=min(terms)
        h+=max(terms)
    need(l>0,'nonpositive or unresolved physical path')
    if r<0:
        l,h=h,l
    lo=power(l,1/r,10**digits)[0]
    hi=power(h,1/r,10**digits)[1]
    need(0<lo<=hi and (hi-lo)*10**digits<=2,'unresolved reference')
    return lo,hi

def decode(value):
    if value in (None,''):
        return None
    x=float.fromhex(value) if isinstance(value,str) and '0x' in value.lower() else float(value)
    need(math.isfinite(x) and x>0,'invalid stored value')
    return F(x)

def label(bounds,values):
    """Joint decision from both returned values, or None for unresolved."""
    l,h=bounds
    x,y=values
    if x is None or y is None:
        return False
    need(0<l<=h and min(x,y)>0,'domain')
    if min(x,y)>=(1-LIMIT)*h and max(x,y)<=(1+LIMIT)*l:
        return True
    if min(x,y)<(1-LIMIT)*l or max(x,y)>(1+LIMIT)*h:
        return False
    return None

def compare(bounds,first,second):
    """Sign of first minus second worst absolute relative error. None if unresolved."""
    l,h=bounds
    need(0<l<=h and min(*first,*second)>0,'domain')
    points={l,h}
    for pair in (first,second):
        kink=(min(pair)+max(pair))/2
        if l<kink<h:
            points.add(kink)
    def worst(pair,t):
        return max(t-min(pair),max(pair)-t)
    diffs=[worst(first,t)-worst(second,t) for t in points]
    if min(diffs)>0:
        return 1
    if max(diffs)<0:
        return -1
    if min(diffs)==max(diffs)==0:
        return 0
    return None

