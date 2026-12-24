# Three reports that fit in pairs

Choose one of three cards with equal chances. Three observers each ask
whether their own card was drawn. Any two answers identify the card.
For any two observers, a yes fixes the other's answer as no.
A no leaves both answers possible for the other observer.

Can we draw the three reports as points, with their distances to the
constant and full reports fixed by entropy, and with every pair as far
apart as a block-averaging calculation suggests? Each pair fits on its
own. All three cannot fit together. Every distance below is **squared**.

## The two measurements

[CrossingReports.lean](CrossingReports.lean) uses Std. In
`Connections.CrossingReports`, `two` proves that on two cards one report
always determines the other. On one card every report is constant.
`three` exhibits two incomparable reports. Permuting the cards gives
the other pairs. Crossing here means neither determines the other.
It does not require all four combinations of answers.

For the matrix comparison add a fourth, dummy card. Every report
recognizes it separately. The base report now says real or dummy.
The joint report names all four cards. On each block of equal answers
replace every entry of a vector by the block's average. The resulting
matrix is the orthogonal projector onto vectors constant on each block.
Indeed the removed part sums to zero on each block.

Multiply those matrices by six to make their entries integral.
`padded` and `padded_other_legs` sum the squared entry differences.

| Comparison | Scaled sum | Divided by the base-to-joint sum |
| --- | ---: | ---: |
| Base to joint | 72 | 1 |
| Either nested leg | 36 | 1/2 |
| Two different questions | 54 | 3/4 |

The projectors themselves are consistent. The drawing test takes
only their last ratio and **replaces** their nested values with the
following entropy values.

## Why the nested values change

On the original cards, the singleton answer has surprise log 3 once
and the other answer has surprise log(3/2) twice. Average, then divide
by the full report's entropy log 3. This gives the first leg h. The
second leg is 1-h. Here is the padding argument by hand. Give all four
cards equal probability. The common real-or-dummy
flag contributes the same entropy to each report. The real branch
carries three quarters of the original information, so dividing each
gap by the padded full gap gives the same ratios.

    h = 1 - 2 log(2) / (3 log(3)) = 0.5793801643 approximately.

Since 2^14 < 3^9 and 3 < 2^2, taking natural logs puts h strictly
between 4/7 and 2/3. Consequently R = h(1-h) lies strictly between
2/9 and 12/49. [ThreeObservations.lean](ThreeObservations.lean) proves
the frequency calculation and bounds in `Connections.ThreeObservations`
as `three_card_entropy`, `ratio_bounds` and `radius_bounds`.

## Why the third report matters

Place the base at zero and the joint point on a unit axis. Subtracting
the two prescribed distance equations fixes each report's component
along that axis at h. Its remaining vector has squared length R.
For two reports the maximum separation is 4R, achieved by opposite
vectors. The theorem `pair_realized` constructs a pair at exactly 3/4.

For three remaining vectors u, v and w, the sum of the three pair
separations equals 9R minus the squared length of their sum. Thus the
average is at most 3R, approximately 0.7310963686. At least one pair
falls short of 3/4. The proof uses no equal-distance assumption.
`simultaneous` and `obstruction` give the bound in any real inner product
space. The construction in `sharp` attains it with three equal distances
in three dimensions. Since R is positive, no smaller multiple of R
can bound the sum in every configuration.

The separate pair construction leaves directions free. Suppose instead
that the two residuals lie on specified lines in the space of report
points. If the lines have unit generators with inner product minus one
half, `contrast_lines` allows only R or 3R. Even 3R is less than 36/49
and therefore below 3/4. This direction constraint is an extra assumption.

## What the existing information results supply

These are background results from the [earlier finite report studies](https://github.com/DNYoussef/gcc-lean-lab/tree/4077b705877d992be2b71ff95e32149def436fd5/studies/connected/Shtukas%20and%20Tensor%20Geometry).
The following comparison is by hand.

- `Readings.lean`, lines 13-20, defines average surprise for a finite
  uniform source. `DistanceLaws.lean`, lines 10-26, assumes bounds for
  refinement, uniform reports and replicated reports, alongside
  nonnegativity, symmetry and the triangle inequality.
- `NestedDistance.lean`, `Reading.nested_distance` at line 67, gives
  squared distance equal to entropy difference under those laws when
  one report determines the other. This motivates the two prescribed
  sides. `SharpDistance.lean`, `Reading.attainable` at line 20, concerns
  one chosen pair at a time.
- `FourCorners.lean`, `Reading.corner_slack` at line 16, reduces the
  corner test here to one minus the normalized crossing separation.
  Three quarters passes that test. It still fails the shared drawing.

The two new files stand alone. They import no earlier study modules.
The frequency and block interpretations above supply the link by hand.
The result rules out this combination of distances in a shared inner
product space. It assigns no crossing distance to any external theory.
