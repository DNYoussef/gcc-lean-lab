"""Check rational inequalities only. No numerical equation solves."""
from fractions import Fraction as F


def check(ok, label):
    if not ok:
        raise ValueError(label)


def clock(p, upper):
    a = (F(4,3)**p - 1)/(12*p)
    middle = 1 + 6*p*a
    power = F(p+2,p)
    check(upper > 0 and upper**power.denominator * middle**power.numerator > 1,
          "invalid clock bound")
    check(a < F(1,22) and 2*a*upper*(1+a) < F(1,30), "clock envelope")
    print("CLOCK", p, a, middle, upper)


d = F(3,80)


def gap(q):
    return d + (q-1)*d*d/(2*(1+d)) - (1+F(q,22))/30


clock(3,F(21,50))
clock(4,F(1,3))
try:
    clock(3,F(2,5))
except ValueError as e:
    check(str(e) == "invalid clock bound", "wrong control failure")
else:
    raise ValueError("accepted a false clock bound")

check(gap(1) == F(7,2640) and gap(4) == F(61,438240), "affine separation")
check(gap(5) < 0, "missing scope control")
base = 1 + F(3,40)*(F(3,4)**2-1)
reference_lower = 1 + F(10,9)*(1/base-1)
miss = 1 - (1+d)/reference_lower
check(base == F(619,640) and reference_lower == F(1927,1857), "physical endpoint")
check(miss == F(29,154160) and 10**6*miss > 188, "relative shortfall")
print("FALSE_CLOCK_REJECTED Q5_OUTSIDE_ENVELOPE")
print("ONE_STEP_ENVELOPE_OK", gap(1), gap(4), "relative error exceeds", miss)
