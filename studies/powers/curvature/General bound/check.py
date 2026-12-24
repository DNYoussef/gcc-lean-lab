"""Exact rational inequalities for V001. No candidate endpoints or solver calls."""
from fractions import Fraction as F

Y = F(26,25)
R = F(9,10)
B = F(4)
small = F(3,2)
blocks = [(1,1),(2,8),(9,32),(33,64),(65,128)]
eps = F(1,10**12)


def need(test,why):
    if not test:
        raise ValueError(why)


def certificate(a,L,N,delta):
    T = F(4,3)**a
    D = T-1
    p = 1+F(2,a)
    h,H = D/N,D/L
    r = 1+H/2
    M = Y*(1+R*Y*H/(12*a))
    rho = (B+R)*M*r/(a*(p+1))
    if L == 1:
        need(N==1,"first step only")
        d = F(41,100) if a==3 else F(33,100)
        need(d**p.denominator * r**p.numerator <= 1,"clock ratio")
        rho *= (1-d)/(p*(1-1/r))
    need(rho<1,"stage correction")
    need(h*small/(6*a*T**2)>delta,"positive step")
    local = (1-rho)*h**3*small*p*(p+1)/(24*6*a*T**4)
    need(local>delta,"local margin")
    # T^(-p-1) = (3/4)^(2a+2). Cancel b before decoding.
    gap = (1-rho)*h**2*p*(1-F(3,4)**(2*a+2))/(24*6*a*r**4)
    need(gap>N*delta/small,"global margin")
    return ((gap-N*delta/small)/Y**4-delta)*10**6


# One saved chart 01 endpoint in both implementations. Outward reference
# bounds follow from the exact physical equation y^9 = (1-63/1920)^(-10).
lo = F('1.03776555081549785584')
hi = F('1.03776555081549785585')
ref9 = (1-R*F(7,192))**(-10)
need(lo**9 < ref9 < hi**9 < Y**9,"physical bracket")
w = F(float("1.0377656636668113"))
need(float(w).hex()=="0x1.09ab02b25c563p+0","witness token")
wppm = max(abs(w-u)/u for u in [lo,hi])*10**6
need(wppm < F("0.108745"),"witness")
need(blocks[0][0]==1 and blocks[-1][1]==128 and
     all(i<=j for i,j in blocks) and
     all(j+1==k for (_,j),(k,_) in zip(blocks,blocks[1:])), "coverage")
print("clock low high ideal_ppm perturbed_ppm (rounded for display)")
values = []
for clock in (3,4):
    for low,high in blocks:
        exact = certificate(clock,low,high,0)
        lower = certificate(clock,low,high,eps)
        need(lower > wppm and (low>1 or lower>1),"cannot exclude")
        print(clock,low,high,format(float(exact),".9f"),format(float(lower),".9f"))
        need(low != 1 or lower > 22,"one-step margin")
        values.append((exact,lower))
need(min(v[0] for v in values) > F("0.116098"), "ideal margin")
need(min(v[1] for v in values) > F("0.116024"), "perturbed margin")
try:
    certificate(3,65,128,F(1,10**8))
except ValueError as err:
    need(str(err)=="local margin","wrong rejection")
else:
    raise ValueError("excessive perturbation accepted")
print("REJECTED_EXCESSIVE_PERTURBATION")
print("WITNESS_PPM",float(wppm),"LOWER_PPM",*(float(min(x)) for x in zip(*values)))
print("CLOCK_BOUND_OK")
