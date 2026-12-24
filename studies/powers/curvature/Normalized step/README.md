# V001. Eight power charts finish low

For y' = y^(19/10)/(6 x^3), y(1) = 1, stop at x = 4/3.
Use explicit midpoint in t = x^a and z = y^b, with uniform t steps.
For a in {3,4} and b in {3/2,2,3,4}, the relative endpoint error
exceeds 0.108745 ppm at every count N = 1 through 128. It exceeds
one ppm throughout N = 1 through 32. These are exact-real inequalities.

The argument works because a negative power of the physical state
makes the exact decrement depend only on time. Each numerical step
decreases this quantity too little. The deficits therefore add.

## One step from a positive numerical state

Write r = 9/10, d = r/b, p = 1+2/a, C = b/(6a), h = (1+d)/2.
Then z' = C t^(-p) z^(1+d). Carry W = z^(-d) = y^(-r) for the
analysis. The exact W is

    E(t) = 1 - (3/40)(1-t^(-2/a)),   E'(t) = -r/(6a) t^(-p).

In particular E ends at 619/640. Assume 1 >= W >= E(t), initially
equality. This gives t^(-2/a) <= W. The proof below propagates the
assumption. Set step length s = ((4/3)^a - 1)/N and define

    m = t+s/2,  v = s/(2m),  F = (1-v)^p,
    A = C s t^(-p)/W <= C s/t = 2 C v/(1-v).

The first slope divided by z and multiplied by s is A. The midpoint
state is z(1+A/2), so the final state is z(1+u), where

    u = A F (1+A/2)^(1+d).

Both updates are positive. The numerical W decrement is
W [1-(1+u)^(-d)]. For 0 < d < 1 this satisfies

    [1-(1+u)^(-d)]/(d u) <= (1+u)^(-h).

Indeed put w = log(1+u)/2. After dividing the left side by the right
side the result is sinh(d w)/(d sinh(w)), at most one by convexity
of sinh on the nonnegative half-line.

Divide both decrements by M = r s m^(-p)/(6a) = W d A F.
The numerical decrement divided by M is at most

    [(1+A/2)^2/(1+u)]^h
    <= [1+A(1-F)+A^2/4]^h
    <= 1+h[A(1-F)+A^2/4].

The middle inequality uses u >= A F and the nonnegative slack in the
upper bound. The last uses concavity. Because 1 < p < 2, the third
derivative of (1-v)^p is positive, giving

    1-F <= p v [1-(p-1)v/2].

Thus the numerical ratio is at most 1 + v^2 B(v), where

    B(v) = 2 h C p [1-(p-1)v/2]/(1-v) + h C^2/(1-v)^2.

This increases with v because (p-1)/2 < 1. It also increases with b,
since h C and h C^2 are proportional to b+r and b(b+r).

## What the exact decrement has that the numerical step lacks

The exact decrement divided by M is the average of (1+w)^(-p)
over -v <= w <= v. Its lower bound is

    1 + v^2 p(p+1)/6 + v^4 p(p+1)(p+2)(p+3)/120.

Use Taylor through degree five about zero. The sixth derivative is
positive throughout and all odd terms average to zero. Here v < 1.

In a count range L through U, let D = (4/3)^a - 1 and V = D/(2L+D).
Then v <= V. Use b = 4 in B, and set

    g = p(p+1)/6 - B(V).

Only for L = U = 1, add V^2 p(p+1)(p+2)(p+3)/120 to g, since then
v equals V. The rational check gives g > 0 in every row below.
Consequently the exact decrement exceeds the numerical one by at
least M v^2 g. That proves the induction step W_next >= E(t+s).
The numerical decrement itself is positive, so W_next <= 1 as well.

## Accumulation and physical error

For each interval and every t <= q <= t+s, q/m >= 1-v >= 1-V.
As p+2 < 4, this implies m^(-p-2) >= (1-V)^4 q^(-p-2).
Integrate that inequality, then sum the deficits. Since s >= D/U,

    W_final - E_final >= r g (D/U)^2 (1-V)^4 /(24a)
                         * [1-(3/4)^(2a+2)]/(p+1).

The physical relative shortfall is 1-(E_final/W_final)^(1/r).
Since 1/r > 1 and E_final <= W_final <= 1, this is at least
1-E_final/W_final >= W_final-E_final. No error cancellation is needed.

| Counts | Lower bound in ppm, a = 3 | Lower bound in ppm, a = 4 |
| --- | ---: | ---: |
| 1 | 96.909653 | 114.429500 |
| 2 through 8 | 4.909903 | 7.079848 |
| 9 through 32 | 1.320822 | 2.766008 |
| 33 through 128 | 0.110995 | 0.259766 |

Run python -I -S -B check.py here. It computes eight rational lower
bounds, rounding displayed decimals down. The negative control rejects
claiming 0.12 ppm from these same constants. That rejection does not
prove the true error can be that small. The proof is analytical and
the script checks its arithmetic only. It neither simulates trajectories
nor bounds floating-point rounding, prices, or any different equation.
