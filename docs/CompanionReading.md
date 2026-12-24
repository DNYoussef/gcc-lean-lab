# Reading the companion proofs

Can a change of coordinates make a cost arbitrarily small? For the
same four rows, one rule allows it and another gives a minimum of 25.
The difference is who gets to choose the coordinates.

## One frame or four?

Take four nonzero rows of two real numbers each. A frame is a linear
change of coordinates with determinant one. Multiply the four squared
lengths after the change to get the [cost](../studies/connected/Matching%20equations/SharedFrame.lean#L14-L15).

* **Choose separately.** Give each row its own frame.
  [`four_small`](../studies/connected/Matching%20equations/SeparateFrames.lean#L27-L33) puts the product below any
  positive target. That says how close we can get to zero. Every
  allowed frame is invertible, so no nonzero row actually becomes zero.
* **Choose together.** Start with the positive coprime integers 2 and 3.
  [`from_sum`](../studies/connected/Matching%20equations/CanonicalRows.lean#L12-L19) gives four integer rows satisfying
  [`Good`](../studies/connected/Matching%20equations/Points.lean#L9-L27). Their height is the sum, 5. For rows satisfying
  those conditions, [`attained`](../studies/connected/Matching%20equations/LiftRows.lean#L36-L41) gives the square of
  the height as the least cost with one shared frame. Thus the example
  costs at least 25, and a [minimizing frame exists](../studies/connected/Matching%20equations/FourRows.lean#L14-L16).
  The assumptions on the rows matter here.

To compute [height](../studies/connected/Matching%20equations/Points.lean#L29-L33), split the rows into two pairs and
multiply the absolute determinants of those pairs. Take the largest
of the three possible products. For any four real rows,
[`half_sum`](../studies/connected/Matching%20equations/PairProducts.lean#L37-L40) says the largest is half their sum.
Rescaling each row by a nonzero factor [scales all three products](../studies/connected/Matching%20equations/PairProducts.lean#L63-L69)
by the same positive multiplier. Their order survives. Their numerical
values can change.

## When can two explanations fit one reading?

Consider predictions of 113314 and 112984. Allow an error of one unit
plus a fraction of each prediction. The two [overlap examples](../parts/crossmath/Examples.lean#L23-L29)
use the [same error rule](../parts/crossmath/Observations/Noise.lean#L47-L49). At one part in a thousand,
the two error allowances add up to 228.298, less than the gap of 330.
At 164 parts in 113149, they add up to exactly 330.
The intervals touch, so one reading can now fit both. This tests
compatibility. It assigns no probability to either prediction.

A match at one input is weaker than a match for every input. Suppose an
integrable random variable has mean zero and the stated
[logistic tail](../studies/connected/Matching%20equations/LogisticArea.lean#L10) with positive scale. Compare its absolute
value with a nonnegative threshold and average the [larger value](../studies/connected/Matching%20equations/ThirdLine.lean#L11).
Can that whole curve equal the [smooth maximum](../studies/connected/Matching%20equations/ThirdLine.lean#L24-L28)
of zero, zero and the threshold, plus a constant? [`no_fit`](../studies/connected/Matching%20equations/SharedLaw.lean#L33-L40)
rules this out for any fixed positive width and any real offset.
The statement allows isolated points of agreement.

## How much information does another report add?

Use a nonempty finite source with equally likely inputs. A cell consists
of all inputs giving the same report. The [definitions](../studies/connected/Shtukas%20and%20Tensor%20Geometry/Readings.lean#L13-L25)
measure surprise by the natural log of the reciprocal cell probability,
and entropy by average surprise.

* If every label occurs equally often and at least once,
  [`uniform_entropy`](../studies/connected/Shtukas%20and%20Tensor%20Geometry/CellEntropy.lean#L79-L82) gives the natural log of the
  label count. Merely counting possible labels misses the equal-size
  assumption.
* Under the uniform distribution on all input tuples, both
  [entropy and the variance of surprise](../studies/connected/Shtukas%20and%20Tensor%20Geometry/CopyMoments.lean#L93-L104)
  scale by the number of copies. This is a product experiment.
  Duplicating a recorded answer has a different dependence structure.
* For a second report with a fixed label count, take a positive integer
  block size so the count times that size equals the source size.
  Require the first entropy to reach the log of the label count.
  In each first-report cell, the number of second labels times the block
  size must fit within the cell size plus two blocks. Then
  [`cell_error`](../studies/connected/Shtukas%20and%20Tensor%20Geometry/ReadingError.lean#L30-L34) bounds the entropy increase by the
  natural log of three plus the standard deviation of the first surprise.
  This is an upper bound. It promises no positive gain.

## Which changes of allocation are possible?

Under the [claims and disclosure rules](../studies/agency/Disclosure.lean#L9-L17), three pair
claims sum to more than two. Call the excess the gap. We can choose
one initial split of a unit. It must respect the third person's floor.
Give each person a nonnegative limit on how far their share can move.
[`strict_caps_iff`](../studies/agency/DisclosureCaps.lean#L7-L21) gives two requirements
for credible outcomes after disclosure and silence with a strict
incentive to disclose.

1. The gap must fit both twice the third person's cap and twice the
   sum of the first two caps.
2. Payment plus loss must exceed the gap plus cost.

The two tests together are necessary and sufficient. Equality is
allowed in the first and fails the second. The result guarantees
some starting split works when the tests pass. It makes no prediction
about which split people will choose.

## What does a numerical exclusion prove?

For a positive time and state in power coordinates, [`transported`](../studies/powers/costs/Transport.lean#L23-L28)
computes the transformed slope when both powers are nonzero. The
[inverse](../studies/powers/costs/Transport.lean#L19-L21) needs positive input. A zero power requires
separate treatment. These identities alone give no integration accuracy.

The following proofs exclude particular settings by exceeding one part
per million in relative error. The numbers identify settings in the
calculation.

* [`fail140` and `fail212`](../studies/powers/costs/LogCases.lean#L64-L70) use a lower bound on the
  reference value. Check that premise before applying either exclusion.
* For log time with eight power states, [`fail`](../studies/powers/costs/LogTimeState.lean#L155-L158) rules out
  the listed indices. The double logarithm belongs to a separate case. [Repeated log state](../studies/powers/costs/RepeatedLogState.lean#L209-L212) covers indices
  213 through 215. Neither list rules out every logarithmic scheme.

For the [positive solution on the stated interval](../studies/powers/costs/PhysicalBoth.lean#L8-L19),
[`physicalFrontiers`](../studies/powers/costs/PhysicalBoth.lean#L32-L37) assumes the designated
extra settings fail. In the 400 settings with one, two, four or eight
steps, both cost models give the same work and size frontier. Only
223 (eight ordinary steps) and 228 (one step with squared state) remain.
The short lists above illustrate how to prove the exclusions.

Allow every positive integer step count on the same charts and five
ordinary steps replace eight. In the new numbering,
[`frontiers`](../studies/powers/costs/AllCounts.lean#L65-L67)
in `studies/powers/costs/AllCounts.lean` gives 455 for ordinary and
57 for squared state. At a price of 32 per unit of size, the two bills
favor different choices on the smaller menu but both favor five
ordinary steps on the larger one. See the cost table in
`studies/powers/costs/README.md` for the modeled charges.

## How far does agreement on one menu extend?

Two files supply fixed inputs. [`trials`](../studies/tradeoffs/Affine%20proof/Measurements.lean#L2-L16) records 85
estimates with work and size. [The menu](../studies/tradeoffs/Example%20proof/Table.lean#L629) joins 600 rows whose
[error column](../studies/tradeoffs/Example%20proof/Table.lean#L2-L10) scales reported floating-point errors to
integers. These definitions let a reader check what entered each
comparison. They cannot certify how the measurements were obtained.

For a stronger question, suppose neither comparison ranks an option
above itself. A frontier keeps the options in a menu that no other
option beats. [`universal`](../studies/tradeoffs/Proof/Universal.lean#L20-L23) shows that the two rules
produce the same frontier for every menu exactly when they agree on
every ordered pair. A [two-option menu](../studies/tradeoffs/Proof/Universal.lean#L8-L10) tests a
particular pair. Agreement on one large table can hide a disagreement
between options that both lost.

## How to check the proofs

If a line moves, open the linked file and search for the declaration
name. For links with descriptive labels, use these search terms.
The two overlap examples in `Examples.lean` are unnamed. Both contain `113314`.

| Topic | File and search terms |
| --- | --- |
| Frames | FourRows (`minimum`). PairProducts (`rescale`). SharedFrame (`cost`). Points (`height`). |
| Readings | Noise (`fits`, `overlap`). LogisticArea (`tail`). ThirdLine (`envelope`, `pool`, `in_lab`). |
| Reports | Readings (`surprise`, `variance`). CopyMoments (`H_copies`, `variance_copies`). |
| Allocation | Disclosure (`Domain`, `Credible`). |
| Numerical exclusions | RepeatedLogState (`fail`). PhysicalBoth (`Solution`, `reference`). Transport (`inverse`). |
| Menus | Table (`Row`, `menu`). Universal (`pair`). |

From the repository root, follow "Reproduce the proof checks" in
`studies/README.md` for the companion studies. To check the overlap examples,
build the `CrossMath` target, which includes `Observations`, then check
`Examples.lean` as shown in "Start here" in `parts/crossmath/README.md`.

    lake build CrossMath
    lake env lean parts/crossmath/Examples.lean
