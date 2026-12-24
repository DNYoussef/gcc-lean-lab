"""V001. Rational bounds only, no solver or data files."""
from fractions import Fraction as F
if not __debug__: raise RuntimeError("checks require assertions")

def bound(a,L,U):
    p=1+F(2,a)
    D=F(4,3)**a-1
    v=D/(2*L+D)
    # Joint upper bounds for h*C and h*C^2 increase with b.
    products=[]
    for b in (F(3,2),F(2),F(3),F(4)):
        C=b/(6*a)
        h=(1+F(9,10)/b)/2
        products.append((h*C,h*C*C))
    H,J=products[-1]
    assert all(i<=H and j<=J for i,j in products)
    correction=2*H*p*(1-(p-1)*v/2)/(1-v)+J/(1-v)**2
    gap=p*(p+1)/6
    if L==U==1:
        gap+=p*(p+1)*(p+2)*(p+3)*v*v/120
    g=gap-correction
    assert g>0
    integral=(1-F(3,4)**(2*a+2))/(p+1)
    dW=F(9,10)/(6*a)*g*(1-v)**4*(D/U)**2*integral/4
    return dW*10**6

def check(limit):
    rows=[]
    for a in [3,4]:
        first=1
        for L,U in [(1,1),(2,8),(9,32),(33,128)]:
            assert L==first
            first=U+1
            value=bound(a,L,U)
            if value<=limit or (U<=32 and value<=1):
                raise ValueError((a,L,U))
            rows.append((a,L,U,value))
        assert first==129
    return rows

try:
    check(F(12,100))
except ValueError as e:
    assert e.args[0]==(3,33,128)
    print('REJECTED stronger bound from these constants')
else:
    raise AssertionError('control failed')
for a,L,U,v in check(F(108745,10**6)):
    print(a,L,U,'ppm lower bound (rounded down)','%d.%06d'%divmod(int(v*10**6),10**6),'exact',v)
print('NORMALIZED_STEP_OK 8 charts, all 128 positive counts, 8 inequalities')
