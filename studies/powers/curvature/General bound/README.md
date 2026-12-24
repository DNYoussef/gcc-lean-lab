# Eight chart pairs from one curvature estimate

For V001, keep chart 01 at one step. Its recorded pair of endpoints
has worst error below 0.108745 parts per million (ppm). For clocks
3 and 4 and state powers 3/2, 2, 3 and 4 the explicit midpoint method
undershoots by more than 0.116098 ppm in exact arithmetic at every
count from 1 to 128. This covers charts 86 to 89 and 96 to 99.

The bound still exceeds 0.116024 ppm if a reduced implementation starts
exactly at one and each full update and final decode has absolute error
at most 1e-12 relative to the ideal map at its current input. Include
setup, clock and stage effects in that update allowance. This robustness
statement is conditional. The checker does not prove a library error
bound. No error bound on the literal implementation is needed when scoring
the worse of two endpoint errors. This argument uses no candidate results.

## The two competing effects

In the following, powers and inequalities refer to real arithmetic.
The equation is y' = x^(-3) y^(19/10)/6 from x = 1 to 4/3, y(1) = 1.
Take t = x^a, z = y^b. Write R = 9/10, C = b/(6a), p = 1+2/a,
q = 1+R/b. Then z' = f(t) z^q with f(t) = C t^(-p). The endpoint
T = (4/3)^a, and the exact physical endpoint y satisfies
y^9 = (1 - R*7/192)^(-10). Thus y stays between 1 and Y = 26/25.

Consider one panel starting at time u with state z between 1 and the
exact state there. Write h = (T-1)/n, m = u+h/2. In the autonomous
clock obtained by integrating f, the equation becomes dz/ds = z^q.
Its exact advance over H = h f(m) is at least

    H (z + H z^q/2)^q.

Indeed the autonomous path lies above its initial tangent. Integrate
the q-th power of that tangent and apply convexity at its midpoint.
The true autonomous duration exceeds H by at least h^3 f''(m)/24.
To see this, expand f about m through degree three. The fourth
derivative is positive, odd terms integrate to zero, and the quadratic
term gives this deficit. The extra duration adds at least that deficit
times z^q. All compared flows exist by order preservation below the
physical solution.

The actual midpoint stage uses f(u) instead of f(m). It is too large.
Write Z = z + h f(u) z^q/2. By the mean value theorem the excess in
the numerical increment over the displayed expression is at most

    H q Z^(q-1) h (f(u)-f(m)) z^q / 2.

Divide by the positive deficit h^3 f''(m) z^q/24. The ratio is at most

    12 q Z^(q-1) m^2 (f(u)-f(m)) / (h p (p+1)).

For a block L through N, put h0 = (T-1)/N, h1 = (T-1)/L, r = 1+h1/2.
Since z^(q-1) <= Y^R <= Y and R/b < 1, concavity gives

    Z^(q-1) <= Y (1 + R Y h1/(12a)) = M.

Also 1-(u/m)^p <= p(1-u/m). Substitute into the ratio and use
m/u <= r, u^(1-p) <= 1. For clock powers 3 and 4 and state powers from 3/2 through 4,
the ratio is at most

    rho = (4+R) M r / (a (p+1)).

For the single panel u = 1 and m = r. Tighten this bound by multiplying
by (1-d)/(p(1-1/r)), where d <= r^(-p) is checked by integer powers.
Use d = 0.41 for a = 3 and 0.33 for a = 4. The checker verifies rho < 1
after this adjustment and in each remaining block.

## From a panel to the endpoint

The ideal local shortfall is therefore at least
(1-rho) h^3 f''(m)/24, dropping z^q >= 1. For perturbation allowance
delta, the checker bounds f'' below by C p(p+1)/T^4 and the ideal
increment below by h C/T^2. Both the shortfall and increment exceed
delta. Inductively the computed state stays above one after each step
and below the exact solution. The exact map cannot shrink a positive
state gap since the slope increases with state. Thus local lower bounds
add, with a loss of at most n delta.

A uniform minimum curvature would waste the high curvature near the
start. On each panel, for every t there, m/t <= r and p+2 <= 4, so
f''(m) >= f''(t)/r^4. Integrating and summing yields

    sum h f''(m) >= C p (1 - (3/4)^(2a+2)) / r^4.

For physical relative error, divide the transformed gap by at most
b Y^4. This follows from the derivative of y^b and the exact endpoint
bound. Subtract delta for decoding, since the denominator is at least
one. Cancelling b gives the final lower bound

    ((1-rho) h0^2 p (1-(3/4)^(2a+2)) / (24*6a*r^4)
      - N delta/(3/2)) / Y^4 - delta.

## What this permits

The following comparison holds for the exact midpoint method with the
[exact chart 01 bounds](../Prices/README.md). It also holds for the
recorded V001 values. The [kernel check](../Implementation/README.md)
limits the absolute endpoint discrepancy to less than 1.097e-15 on the
eight charts. On a different implementation, justify the perturbation
allowance above and the witness and costs afresh before using this cut.

In the V001 nominal cost formulas, chart 01 at one step has literal
work 49 and size 17, reduced work 15 and size 5. All eight rivals
have literal work 5+44n and size 17, reduced work 6+18n and size 7.
Thus all lose on raw error without any resource saving. At one step
the bound also exceeds 22 ppm, so even where literal resources tie
the rival fails one ppm. At larger counts work is strictly higher.
This protects both frontiers with or without the one-ppm floor, and
all cheapest passing ties at nonnegative size prices. It does not
exclude these regions when the goal is to find a specified poor target.

Run python -I -S -B check.py. It uses two clocks and five count blocks,
exact fractions and the single saved witness endpoint shared by both
implementations (V001, chart 1, one step in Full V frontier/Cells.csv.gz).
It checks the constants in this derivation and rejects an excessive
perturbation allowance. Expect CLOCK_BOUND_OK. There is no extrapolation
past 128 steps or to other trips. The companion Prices/check.py with
--reader checks the source price laws and all three witness records.
Require both PRICE_SOURCE_AND_THREE_ROWS_OK and COST_LINES_OK.
