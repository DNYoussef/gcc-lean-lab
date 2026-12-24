# Eight coordinate pairs on V001

Keep chart 05 at six steps for the price test. It passes the joint accuracy
requirement and costs less on each bill than any positive count on 86, 87,
88, 89, 96, 97, 98 or 99. None can be a cheapest passer, even in a tie.
Keeping every point on the error frontiers takes a different test.

## Where the prices come from

Start at x = y = 1 and stop at x = 4/3. The equation is
dy/dx = y^(19/10)/(6 x^3). For the charts here, the clock v = x^p and
state u = y^q give du/dv = (q/(6p)) v^(-2/p-1) u^(1+9/(10q)).
The eight targets pair p = 3 or 4 with q = 3/2, 2, 3 or 4. Chart 01
uses (-2,-1) and chart 05 uses (-2,1).

Let n be a positive integer. Each entry gives work, then size.

| Chart | Literal | Reduced (autonomous_package) |
| --- | --- | --- |
| Each target | 5 + 44n, 17 | 6 + 18n, 7 |
| 01 | 5 + 44n, 17 | 6 + 9n, 5 |
| 05 | 5 + 44n, 8 | 4 + 9n, 3 |

The literal maps charge size 8 for changing time and 9 for changing state.
None uses logs. On the reduced bill each target has two nontrivial powers
and two multiplies including the coefficient. For 01 and 05, time drops
out, leaving one power and one multiply. With b these body counts and t,s
the time and state change flags, size is b + t + 2s. Work is 2 + 2(t+s)
plus 10 + 2b per step, saving 5 per step when time drops out.

## Three tests

1. Cheapest joint pass at the recorded price of 32 per size unit.
   Target prices start at 593 and 248 and increase by 44 and 18 per step.
   Chart 05 at six steps costs 525 and 154. Its error is below 0.958949
   parts per million (ppm), within the one ppm limit. No target error
   bound is needed. A lower bound strictly above one ppm would instead
   prove failure at any price. For variable nonnegative size prices, 01
   at one step already beats every reduced target and every literal target
   from two steps on. For literal one step the 01 price ties. The strict
   05 comparison there requires a size price above 220/9.

2. Frontier with every passing error scored as one ppm.
   Chart 01 at one step passes with work and size of 49 and 17, or 15
   and 5. This excludes every reduced target and every literal target
   with at least two steps by strict resource improvement. At one literal
   step resources coincide. Require target joint error strictly above
   one ppm to exclude it this way. A passing target would tie this
   witness on all three coordinates. Preserving every setting on the
   frontier requires respecting such ties.

3. Raw frontier. Compare work and size separately and use the worse
   relative error of the two implementations. Each row below suffices
   if the target count reaches the indicated minimum for the bill and
   the target error is at least the stated number. The witness is
   strictly below that number. A cheaper price alone cannot prove this.

| Retained chart and steps | First literal n | First reduced n | Error threshold in ppm |
| --- | --- | --- | --- |
| 01 at 1 | 1 | 1 | 0.108745 |
| 01 at 8 | 8 | 4 | 0.001688 |
| 05 at 6 | 6 | 3 | 0.958949 |

For instance, if the one-step lower bound exceeds one ppm, it covers
both error tests there. For counts 2 through 7 on the literal bill,
0.108745 ppm suffices. From count 8 through the archived cap of 128,
0.001688 ppm suffices. These are sufficient conditions, not measured
target errors. Invalid settings already fall outside the eligible set.

## A count-dependent alternative in exact arithmetic

If a target lower bound decays with n, compare with chart 01 at the
same n. It matches literal resources and improves reduced resources.
Its exact midpoint error is strictly below 0.19/n^2 ppm. For n at
least two, using 01 at ceil(n/2) instead strictly saves work on both
bills and still gives error below 0.76/n^2 ppm.

To see this, rescale time to s = (1 - x^(-2))/12, ending at T = 7/192.
Then z = 1/y obeys z' = -z^(1/10), with z(0) = 1. Put h = T/n and
a = 24/25. Every step from a numerical value u at step j begins at
u >= 1 - jh. The midpoint stage loses at most h/2 and the update
loses at most h. The exact local flow also loses at most h because
its speed is at most one while positive. Thus all these values stay
between 1 - T > a and 1, by induction.

The exact and midpoint one-step values share the quadratic part
P = u - h u^(1/10) + h^2 u^(-4/5)/20. Since z''' = (2/25) z^(-17/10),
Taylor's theorem gives exact value P + h^3 w^(-17/10)/75 for an
intermediate value w. Expanding the midpoint stage to first order in
its displacement gives P + h^3 (9/800) u^(1/5) xi^(-19/10) for xi
between the stage and u. The exact cubic coefficient lies between
1/75 and 1/(75a^2). The midpoint coefficient lies between 9a/800 and
9/(800a^2), whose upper end is below 1/75. The local difference is
therefore at most D h^3 with D = 1/(75a^2) - 9a/800.

Exact flow never increases separation, since the right side decreases
with z and the derivative of squared separation is nonpositive. After
n steps the z error is at most n D h^3. Reciprocal decoding divides
this error by the numerical z to get relative error in y. The resulting
ppm coefficient 10^6 T^3 D/a is 849139375/4586471424, below 0.19.

This all-count argument concerns real arithmetic. Applying it to two
floating-point implementations needs separate rounding bounds. The
three fixed witnesses above have independent checks for both recorded
binary64 values and real midpoint values. No target endpoint was used.

## Replay

Run from this folder with Python 3.10 or later.

    python -I -S -B check.py

The optional comparison uses the original price code and three archived
rows. Supply the historical reader separately. The public forecast folder
omits the compressed frontier table required by this option.

    python -I -S -B check.py --reader "path/to/Predict before searching"

The optional check pins New equations/Unseen coefficients/audit.py
and compares its cost rules at several counts including the intercept.
It selects V001 indices 128, 135 and 645 in New equations/Full V
frontier/Cells.csv.gz. The frontier convention comes from score.py
there. The normal run checks the three embedded float values and
bounds the real midpoint stages by integer bisection. It compares
ninth powers with the exact endpoint relation y^9 = (640/619)^10,
obtained by integrating the equation. It also checks the rational
bounds in the Taylor argument. The false claim that chart 05 at six
steps is below 0.9 ppm and the false strict literal price improvement
by 01 at one step must both be rejected before COST_LINES_OK.
