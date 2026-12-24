# Why one sixteenth matters

The state rule ranks leading errors for a clock that cancels time.
Moving that clock by one sixteenth reintroduces two terms. For the
three state choices below we can even determine the new leading sign
without computing any K endpoints. This says nothing about which finite
counts pass, their prices or which choices can safely be removed.

## On a matching clock

Use P_j(x) = (x^j-1)/j, with P_0(x) = log x. Affine axis rescaling
preserves explicit midpoint in real arithmetic. Let t=P_p(x), u=P_q(y),
s=m+1, r=1-n. Write a,b for initial and final x. The starting y is one.
The exact W=y^r equals 1+r k (P_s(x)-P_s(a)). Put H=P_p(b)-P_p(a).

If p=s then du/dt = k y^(q-r). In a signed step h=H/N set z=k h/W
at the current state and B=q-r. The midpoint slope multiplier is
M=(1+q z/2)^(B/q). With L(j,v)=log(1+j v)/j, the local log error
(numerical minus exact) is L(q,z M)-L(r,z). At q=0 take M=exp(B z/2)
and L(0,v)=v. Expand

    z M = z + B z^2/2 - r B z^3/8 + O(z^4).
    L(j,v) = v - j v^2/2 + j^2 v^3/3 + O(v^4).

The cubic coefficient is -r B/8 - q B/2 + (q^2-r^2)/3,
which equals C/24 for C=(q-r)(5r-4q). Exact W advances by translation,
so the defects in W add. With Z=kH, the signed relative endpoint error is

    numerical / exact - 1 = C Z^3 / (24 N^2 (1+r Z)^2) + O(N^-3).

Indeed the local W defect is r C (k h)^3/(24 W^2) to leading order.
The average of W^-2 on this clock is 1/(1+r Z). Decoding divides the
sum by r times final W. Thus only C varies with the state choice.

| r | Nearest q | Minimum absolute C at q | Signed C |
| --- | --- | --- | --- |
| 29/20 | 3/2 | 3/2 | 1/16 |
| 33/20 | 3/2 | 2 | 7/80 |
| 12/5 | 2 | 3 | 0 |

At q=r the slope is constant and valid updates are exact. At q=5r/4
the slope in the unnormalized state y^q has exponent 1/5. The local
fourth coefficient is -r^3/512, giving the first global term

    -r^3 Z^4 (2+r Z) / (1024 N^3 (1+r Z)^3).

It is negative in both directions here. See the earlier
[matched-clock calculation](../../forecast/New%20equations/Leading%20transfer%20proof/README.md)
for the fourth-order expansion and propagation.

## Off the matching clock

Put A=s-p, D=k x^A, X=x^(-p), Y=D/W and R=Y/X=k x^s/W. The midpoint
multiplier now includes the time factor (1+p h X/2)^(A/p) and uses
z=h Y. Expand the computed increment of W divided by r h D as

    M - B z M^2/2 + B (2q-r) z^2 M^3/6 + O(h^3),

where M now includes both factors. The exact increment on the same
scale is 1+A h X/2+A(A-p) h^2 X^2/6+O(h^3). Their difference is
-h^2 X^2 G/24+O(h^3), where

    G = A(A-p+6 B R) - C R^2.

By the same translation argument the relative error is

    -H^2 /(24 N^2 W(b)) times the oriented integral from a to b
    of k x^(s-1) X^2 G dx, plus O(N^-3).

All expansions hold uniformly in a positive compact neighborhood of
the path for sufficiently small steps. The summed W errors are O(N^-2),
preventing exit from that neighborhood for large N. Substituting the
exact W in the leading term costs O(N^-4) globally. The oriented
Riemann sum contributes O(N^-3). The sign checks below use the coefficient derived here.

The weights depend on the physical path through R. For these inputs
we need only bounds. On [1,4/3], k=1/7 and r<=12/5 give

    W >= 1-(12/35)(1/3)(4/3)^4 = 1811/2835 > 0,
    x^s <= (4/3)^4 (16/15), since (16/15)^16 > 4/3.
    Hence 0 < R < 19/25 = T.

The first bound uses s-1 < 4 and works even in reverse. For each
table row B>0 and C>=0. Since p is 3 or 4,

    A = +1/16: G <= (1/16-3+6 B T)/16 < 0,
    A = -1/16: G >= (3+1/16-6 B T)/16 - C T^2 > 0.

Thus when the physical power s is above the chosen clock p, the
leading error is positive going forward and negative in reverse.
Below p those signs switch. Even the zero-C choice now has a nonzero
order N^-2 term. This sign test cannot rank other states by magnitude.

Run python -I -S -B check.py here for the exact rational inequalities,
ten-state comparisons and a wrong-nearest control. No numerical solves,
outcomes or floating-point guarantees enter this calculation.
