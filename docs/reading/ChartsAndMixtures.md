# What survives a change of coordinates or sample times?

Before moving a shortcut to a new problem, write down the identity it
uses. Two historical proposals illustrate different tests. These are paper
arguments under the stated assumptions. The linked Lean results do
not verify the full proposals. They have narrower or
different hypotheses. No priority claim is intended.

## Does the same ruler work?

The [chart argument, lines 5-15](../../research/coordinate-charts/translation-and-contraction.md)
asks if a transition H between real coordinates is affine. Suppose

    H(x+a) = H(x)+b       H(r*x) = s*H(x)+t

for every real x, with a and b nonzero, 0 < abs(r) < 1 and H bounded
on some nonempty bounded open interval. Subtract H(0) to center H.
Then t = (1-s)*H(0) in the original law. Since scaling by r is onto,
s = 0 would force a constant function.

Why is one interval enough? Repeated scaling gives translations by
`d = a*r^n` with increments `b*s^n`. Choose a nonzero d shorter in absolute
value than the interval. Subtract the line of slope c = `b*s^n`/d from
the centered function. The remainder F has period d, so every value
occurs in the bounded interval. Now `F(r*x)-s*F(x) = c*(s-r)*x` is
bounded, forcing s = r. Iterating `F(x) = r*F(x/r)` gives F = 0.
Thus H has slope b/a. This uses a global identity, even if a solver
will only run on a short interval.

For a counterexample to using translation alone, add half the distance
to the nearest integer to x. This continuous increasing chart has
alternating slopes 3/2 and 1/2 and preserves unit translations. A
halving law would force t = 0 at x = 0 and s = 1/2 at x = 2. It fails
at x = 1. A finite check can refute the law but cannot establish it
everywhere. The [basis example, line 17](../../research/coordinate-charts/translation-and-contraction.md)
also explains why dropping boundedness altogether is unsafe.

[Affine uniqueness for means](../../parts/gk/GKRelatives/QuasiArithmetic.lean#L851-L856)
instead assumes continuous increasing generators of the same family.
For a numerical update, affine maps preserve midpoint averages. One
must still transform the field and step length consistently. Neither
classification implies improved accuracy.

## Can a test follow a changed grid?

The [mixture argument, lines 4-12](../../research/exponential-mixtures/arbitrary-grid-certificate.md)
seeks a linear combination of samples whose response to a single
rate x vanishes at m prescribed distinct rates and is positive elsewhere.
The sampling functions are `exp(-time*x)`. With 2m+1 distinct ordered
times, require the response and its derivative to vanish at each rate.
These are 2m homogeneous linear equations. Normalize the earliest
coefficient to one.

A nonzero sum of k distinct exponentials has at most k-1 real zeros
counting multiplicities. Divide out one exponential and differentiate.
Each prescribed order drops by one, and Rolle adds one zero per gap.
This proves the bound by induction. Consequently any nonzero solution
uses all columns, has exactly the prescribed double zeros and no others.
The normalized solution is unique by subtraction. The earliest term
sets a positive sign far to the right and double zeros preserve it.
For positive measures with finite sampled integrals, a zero weighted
sum therefore forces concentration on the listed rates. Distinct-time
uniqueness then determines their weights. This sample count is sharp
for this certificate. A small nonzero sum alone cannot give exact
support. A unit mass arbitrarily close to a listed rate illustrates why.

Take rates 0 and log(3). Write r = exp(-x), so time j contributes r^j.
On times 0 through 4 the test is `P = (1-r)^2*(1-3*r)^2`. Move the final
sample to 5 and reuse the coefficients. At r = 1/3 the result is
-2/27, even for a single allowed rate. This is the negative test on
line 14 of the mixture argument. The repair below is our calculation,
checked in the replay. Multiply P by `1+3*r/8`. The coefficient of
r^4 becomes `9-24*3/8 = 0`. The extra factor stays positive for every
r > 0, so both double zeros survive.
The repaired coefficients on 0,1,2,3,5 are 1,-61/8,19,-63/4,27/8.
This polynomial trick uses integer times. For arbitrary real times,
rebuild the equations using the actual times.

The library proves the [grid substitution](../../parts/crossmath/Observations/Moments.lean#L56-L59)
and [original coefficients](../../parts/crossmath/Observations/Moments.lean#L123-L126).
[ExpZeros](../../parts/connections/Connections/RedshiftGeneral/ExpZeros.lean#L221-L224)
handles distinct zeros. Its [literature notes](../../parts/connections/Connections/RedshiftGeneral/ExpZeros.lean#L28-L48)
give the real-power comparison with Albouy and Fu, Proposition 1.
Those notes also cite Li, arXiv:2611.32270v3, Lemma 2.1, for the
exponential bound counting multiplicities.
[NullTest](../../parts/connections/Connections/RedshiftGeneral/NullTest.lean#L541-L547)
uses five ordered times, positive exponent convention `exp(time*p)`,
nodes 0 and 3, and last coefficient one. Those conventions differ from
the worked example. Moments uses `exp(p*d)`, so at unit spacing d
the example rate x corresponds to p = -x.

## Replay the examples

Run with standard Python 3 and assertions enabled. The coefficient
check multiplies polynomials exactly, independent of floating-point logs.

~~~python
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def H(x):
    return x + abs(x-round(x))/2

for n in range(-8,9):
    x = Q(n,4)
    assert H(x+1) == H(x)+1
assert H(Q(0)) == 0 and H(Q(1)) == H(Q(2))/2
assert H(Q(1,2)) == Q(3,4) != H(Q(1))/2

p = [1]
for a in [-1,-1,-3,-3]:
    p = [u+a*v for u,v in zip(p+[0],[0]+p)]
assert p == [1,-8,22,-24,9]
r = Q(1,3)
assert sum(c*r**j for c,j in zip(p,[0,1,2,3,5])) == Q(-2,27)
fixed = [u+Q(3,8)*v for u,v in zip(p+[0],[0]+p)]
assert fixed == [1,Q(-61,8),19,Q(-63,4),0,Q(27,8)]
print("CHART_AND_MIXTURE_EXAMPLES_OK")
~~~
