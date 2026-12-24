# Two answers, one displayed value

In exact arithmetic, the second of two Newton recipes finishes closer to
the root than the first. In the recorded floating-point runs, both earned
exactly the same error. There are three different questions here. Do the
updates agree? Which exact answer is closer? What survives rounding?

## A rounding certificate

Between 0.5 and 1, adjacent binary64 numbers are spaced by 1/2^53.
Take grid index 5471605179361408. Its value divided by 2^53 prints as
0.6074702051785295. Any point strictly within half a grid step is
closer to that index than to every other index. See
[nearest](RoundingTie.lean#L28) and [uniqueIndex](RoundingTie.lean#L45).
The center and both neighbors are inside this interval of constant
spacing. There is no rounding tie at a midpoint. Lean proves the
statements about distance to the grid. That binary64 has this spacing
and prints this decimal was checked separately, outside Lean.

Read each integer below as the lower end of a closed interval. Add
one for its upper end, then divide both ends by 10^26.

| Point | Lower numerator |
| --- | ---: |
| First approximation | 60747020517852949505259638 |
| Target | 60747020517852949506597729 |
| Second approximation | 60747020517852949506627133 |

For **every** choice in these intervals, the target is strictly between
the two approximations and closer to the second. All three round to the
same grid point. This concerns real numbers, not the recorded runs.
[windows](RoundingTie.lean#L57) proves the inequalities and
cell membership. [witness](RoundingTie.lean#L70) takes the lower ends
as a concrete example. This is also a counterexample to inferring exact
equality from a shared rounded value.

## Where the intervals come from

The two recipes are rows of an unpublished data table of the author's.
Each row, named by a key, records one solver setting. The table's
question X006 asks for the zero of
t = exp(-exp(-x)) - 0.58 between 0.05 and 4, starting at 2.025.
Key 323 takes four Newton updates in asinh(x) with residual t.
Key 443 takes four in atan(x) with residual 1-exp(-t).
Each recorded 0.6074702051785295, zero measured error, 81 scheduled
operations and 36 expression nodes. Keep the settings within the table's
one-part-per-million error limit, then raise every relative error below
1e-13 to 1e-13. Of these settings, none does at least as well as either
recipe on error, operations and nodes and strictly better on one.

A separate ranking rule of the author's picks a third setting, key 387.
Among the unbeaten settings it takes the log of that raised error, the
log of the operations and the plain node count. The raising comes before
the log, so an error recorded as zero still has one. Each of the three is
rescaled to run from 0 to 1, or set to 0 if it does not vary. The setting
whose largest rescaled loss is smallest wins. A tie is broken by the sum
of the three, then by operations, nodes and raised error, smaller first.
Here the first criterion alone decides. Lean does not check this ranking.

The following application uses **external arithmetic**. Lean takes
the three interval inclusions as hypotheses. A separate rational
interval check interprets the written decimal inputs as exact. To
reconstruct it, let g = 1+x^2, h = sqrt(g), and let f' be
exp(-x) times exp(-exp(-x)). Repeat each rule four times from the seed.

- For 323 set d = t/(h f'). Update to x cosh(d) - h sinh(d).
- For 443 set d = (exp(t)-1)/(g f'). Update to
  (x cos(d)-sin(d))/(cos(d)+x sin(d)).

These are subtraction formulas for decoding the Newton correction.
The second stays on the principal branch because |d| < 1, the old
angle is between 0 and pi/2, and the denominator stays positive.
Enclose each arithmetic operation outward on a grid of 10^-100,
with integer square root bounds. Obtain cosh and sinh from exp.
For exp, sine and cosine use degree 140 Taylor polynomials at zero.
All arguments have magnitude at most four, so a remainder bound is
81 times 4^141 / 141! by exp(4) < 81. Check the physical bracket
after every step. The first updated points lie in (0.32,0.33) and
(0.58,0.59). The fourth lie in the first and third windows above.
At the target window endpoints the residual is negative then positive.
Its strictly positive derivative gives a unique root inside.

So the closer finish belongs to exact arithmetic. The recorded binary64
executions are a separate matter, and both show zero measured error.
Rounding only at the end and rounding throughout can differ. The
reported agreement here is an observation, with no claim of general
correct rounding for a solver or its elementary functions.

## A simpler way to distinguish two update rules

Another pair is keys 38 and 62 from the author's earlier R019 table. Both
use ordinary x and seven iterations. The residual transforms sinh(t) and
1-exp(-t) give Newton ratios tanh(t) and exp(t)-1 respectively. For
every nonzero real t the second is larger, as [ratioGap](RoundingTie.lean#L14)
proves. To see it directly put u = exp(t). Their difference is
u times (u-1)^2 divided by (u^2+1). From a common point with nonzero
residual and nonzero physical slope, the two rules give different next
points. That last step is by hand, not in Lean. At zero residual both
corrections vanish. None of this orders the final iterates.

## Sources and replay

The data tables, their solver and the interval check are unpublished.
The question labels and keys are the tables' own row names and do not
point to a public file. The rows are external measurements. The recorded
errors, counts and rankings are not in the Lean file. One recorded value
is there in another form: the grid index 5471605179361408 in
[uniqueIndex](RoundingTie.lean#L45) encodes the binary64 output that both
recipes recorded. Rounding any point of the three windows gives the same
index. The three window constants were computed from the update rules and
the equation, not read from a table. They appear both above and as
hypotheses of [windows](RoundingTie.lean#L57). The equation, bracket, seed
and update rules above are enough to recompute them. The rows and the
comparisons with other settings cannot be checked from this page.

From the repository root, with Lean 4.28.0 and the repository's pinned
Mathlib, run the two commands below. The first builds the imports. The
recorded check used imports that were already built.

    lake build Mathlib.Analysis.Complex.Trigonometric Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.FieldSimp
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/RoundingTie.lean

For separate negative controls in scratch copies, increase every
occurrence of the grid index by one, or reverse the inequality in
ratioGap. The first change breaks windows and the second breaks ratioGap.
