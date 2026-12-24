# Rings | Which differences survive a simpler model?

Suppose you can perturb one oscillator and watch four of them respond.
Which angle makes three possible starting patterns easiest to tell
apart? Two answers, about 48 and 72 degrees, are both defensible.
They depend on what you can measure and what you trust about the clock.

A separate matrix example asks whether removing a hidden state can
change the first detectable order of a coupling. It uses a different
model. No identification of that matrix with the four oscillators is
assumed. No priority claim is intended.

## One ring, two instruments

The starting phases are quarter turns, alternating opposites, or two
adjacent pairs. Advance the first oscillator by one angle and release it.
Coherence is the length of the average of the four unit phase vectors.
The [ring model and readout](../../parts/connections/Connections/Track1B/RingKick.lean#L18-L32)
specify which instantaneous rates are being compared.

**Calibrated rate.** Take known nonzero coupling. Compare the smallest
absolute separation of the three coherence rates, divided by the
coupling magnitude. On the interval from 0 to 90 degrees the unique
[maximum](../../parts/connections/Connections/Track1B/RingKick.lean#L339-L348)
occurs where the cosine is two thirds, about 48.19 degrees.

Try a [60-degree kick](../../parts/connections/Connections/Track1B/RingKick.lean#L207-L247)
with coupling 1. All three coherence readings are 1/4. Their rates in
the order above are 1/8, 3/4 and 3/8. The closest pair differs by 1/4.
A nearest-rate decision works for absolute error strictly below 1/8.
At exactly that error, the measured rate 1/4 could come from either
1/8 or 3/8. A bound that includes equality would be wrong.

**Unknown gain and time scale.** The shorthand `D/Optimal` in the
[calibration draft](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/ring-calibration/switching-threshold.md?plain=1#L4)
means [Discovery/Optimal.lean](../../parts/discovery/Discovery/Optimal.lean#L8-L31).
Here the three readings are squared coherence and its first two time
derivatives. Each candidate explanation may choose its own positive
gain and clock scale. Each reading also has its own bounded relative
error. The permissible error fraction runs from zero up to but
excluding one.

Multiply the value by its second derivative and divide by the square
of the first derivative. For positive triples this [index](../../parts/discovery/Discovery/Calibration.lean#L92-L115)
removes both scales. For example, gain 2 and clock scale 3 multiply
the readings by 2, 6 and 18. Both numerator and denominator acquire a
factor of 36. Independent errors can still move the index. The
[ambiguity test](../../parts/discovery/Discovery/Calibration.lean#L243-L247)
accounts for errors in both candidate explanations.

For positive coupling, take angles whose cosine is at least zero and
strictly below one. On the principal branch that means above 0 through
90 degrees. The [best angle](../../parts/discovery/Discovery/Optimal.lean#L70-L80)
balances the two neighboring index ratios, at about 72.07 degrees.
[optimal](../../parts/discovery/Discovery/Optimal.lean#L210-L216) says
that whenever some allowed pulse separates the three states, this one
does too. [best_threshold and certified_bracket](../../parts/discovery/Discovery/Optimal.lean#L229-L242)
give a strict test. This pulse works at 7.937 percent relative error.
At 7.938 percent no allowed pulse works. These percentages cannot be
compared directly with the absolute rate errors above.

## Can a compromise just switch between those two angles?

The [written proposal](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/ring-calibration/switching-threshold.md?plain=1#L6-L14)
adds a pair of nonnegative losses on a common domain. Each has a
different unique zero and costs one at the other loss's optimum.
With equal weights, either named choice costs 1/2. Thus any third
choice whose losses sum to less than one beats both. Conversely, if
the sum is always at least one, a named choice wins at every weight.
To see why, compare each rival with the first choice at zero and half
weight. The difference is linear between these endpoints. Repeat from
half to full weight for the second choice.

**Check the [constructed example](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/ring-calibration/switching-threshold.md?plain=1#L10).**
An affine coordinate x puts the two angles at 0 and 1. On the interval
[-1/8, 9/8], choose a parameter t between 0 and 2 inclusive and set

    f(x) = x^2*((2-x)^2 - t*(1-x)^2)
    g(x) = f(1-x)
    f(x)+g(x)-1 = 2*(1-t)*x^2*(1-x)^2.

The last identity follows by expansion. At x = 1 the derivative of
f vanishes, so the derivative of g at 0 vanishes too. At the midpoint
each loss equals (9 - t) / 16.
At t = 2 the equal-weight loss is 7/16, below 1/2, even though the
cross-slopes vanish. At t = 1 every point in the example interval
ties at equal weight. This tests a proposed shortcut. Applying it to
the actual instruments would require specifying a common allowed
domain and how each measurement margin becomes a loss.

## Removing a hidden state can change the order

The [flux-cut draft](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/flux-cut-elimination/order-eight-flux-cut.md?plain=1#L4-L10)
uses a formal series in a parameter e. Columns give sources and rows
give destinations. An order-eight barrier means the coefficients at
degrees zero through eight all vanish across the specified directed
cut. It permits nonzero terms at degree nine and above.

The proposed reduction eliminates a block of hidden indices. It
requires the hidden block to be invertible at degree zero. Assign each
index a nonnegative integer weight d. Every entry from j to i must
contain only powers of e of degree at least `max(0, d(i)-d(j))`.
The draft argues that the reduced matrix obeys the same degree bound.
Weights zero on the source side and nine outside therefore preserve
the order-eight barrier. Elimination and truncation above degree eight
also give the same retained coefficients in either order.

Try one hidden state between a source and a target. Take symmetric
links of sizes e and e to the ninth power, respectively. Set the
direct link to zero. The retained link is zero minus the product of
the two links divided by the hidden diagonal.

| Hidden diagonal | Resulting link | First nonzero degree |
| --- | --- | --- |
| 1 | Minus one times e to the tenth power | 10 |
| e squared | Minus one times e to the eighth power | 8 |

The second row is the draft's [failure case](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/flux-cut-elimination/order-eight-flux-cut.md?plain=1#L14).
Its inverse needs negative powers. Truncating the original link at
degree eight loses the ninth-degree term that would have contributed
to degree eight after division. The first row is a hand control under
the regularity assumption.

**What is checked?** The [matrix limit theorem](../../parts/gk/GKRelatives/Volterra.lean#L710-L720)
concerns continuous real matrices and increasingly fine tagged
products, with later factors on the left. It does not by itself prove
the [formal time-dependent extension](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/flux-cut-elimination/order-eight-flux-cut.md?plain=1#L12)
or identify the reduced evolution with the full physical dynamics.
The [source note](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/flux-cut-elimination/order-eight-flux-cut.md?plain=1#L16)
names `QB/FluxCut.escape_iff`, `QB/PulseLaw.no_transition` and
`Virtual.eliminate`. The first two are claims about other results.
The third is a proposed application with checks still required. Treat
those three references as unverified here. [GK.Volterra](../../parts/gk/GKRelatives/Volterra.lean#L39)
is identifiable, but applying it to this cut remains a separate step.
No measured transport rate follows from an order count.

The [ring](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/ring-calibration/ring-calibration-review.md?plain=1#L3-L10)
and [flux](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/flux-cut-elimination/flux-cut-elimination-review.md?plain=1#L3-L10)
review records concern earlier texts. Treat the two current proposals
as written arguments. The linked Lean declarations have their own,
narrower statements.
