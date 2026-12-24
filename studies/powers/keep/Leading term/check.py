"""Exact coefficient and sign checks. No numerical integration or K data."""
from fractions import Fraction as F
if not __debug__: raise RuntimeError('assertions required')
axis=list(map(F,'-2 -1 -1/2 0 1/2 1 3/2 2 3 4'.split()))
R=F(19,25)
Wmin=1-F(12,35)*F(1,3)*F(4,3)**4
xmax=F(4,3)**4*F(16,15)
assert F(16,15)**16>F(4,3)
assert Wmin>0 and xmax/(7*Wmin)<R
for r,expected,closest,c0 in [(F(29,20),F(3,2),F(3,2),F(1,16)),
                              (F(33,20),F(2),F(3,2),F(7,80)),
                              (F(12,5),F(3),F(2),F(0))]:
    coeff={q:(q-r)*(5*r-4*q) for q in axis}
    assert [q for q in axis if abs(coeff[q])==min(map(abs,coeff.values()))]==[expected]
    assert [q for q in axis if abs(q-r)==min(abs(t-r) for t in axis)]==[closest]
    q=expected
    B=q-r
    assert coeff[q]==c0 and 0<B<=F(3,5)
    # r=12/5: q=3 is not an exact method even though C is zero.
    if not c0:
        quartic=r*B*(q+r)/48-q*(B**2-r*B)/8+q*q*B/2-q**3/4+r**3/4
        assert quartic==-r**3/512!=0
    upper=(F(1,16)-3+6*B*R)/16
    lower=(3+F(1,16)-6*B*R)/16-c0*R**2
    assert upper<0<lower
    print('r',r,'nearest',closest,'leading',q,'coefficient',c0,'plus upper',upper,'minus lower',lower)
try:
    assert F(3,2)==min(axis,key=lambda q:abs((q-F(33,20))*(F(33,4)-4*q)))
except AssertionError:print('REJECTED nearest as leading at r=33/20')
else:raise RuntimeError('negative control escaped')
print('CLOCK_PERTURBATION_OK')
