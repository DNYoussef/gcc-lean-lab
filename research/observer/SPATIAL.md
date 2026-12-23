# What can communication reveal about space?

A network can give a perfect distance table and still hide why the
distances have those values. Start with four sites. It costs one to
reach a neighbor and two to reach the opposite corner. There are two
very different ways to obtain exactly these numbers.

* Place four sites at quarter turns on an equator and charge for the
  shorter arc, in quarter-turn units.
* Place four sites on a flat unit square and allow messages along its
  sides only. The diagonals are unavailable.

[CurvatureTest](CurvatureTest.lean) checks that the tables agree. It
uses the arccosine formula on four unit vectors for the arc table.
For the square it proves the lower bound for arbitrary local encodings
and constructs a one-bit schedule attaining each price. These data can
reject **direct** Euclidean travel while remaining consistent with a
flat placement. Even exact measurements of all six pairwise prices
cannot distinguish the two explanations. A test of link availability,
for example opening a direct diagonal across the flat square, changes
what can be inferred. Repeating the original measurements does not.

## Two precision thresholds

[SpatialLimits](SpatialLimits.lean) combines the clock and geometry
proofs. Take complete directed travel timestamps with reciprocal
propagation, constant clock offsets and additive error. Express
distances in travel-time units. No probability distribution is needed.

| Question | Smallest maximum error |
| --- | ---: |
| How closely can direct Euclidean distances fit the exact cycle table? | 0.242640687 |
| What common timestamp error allows a record to fit both the cycle table and a direct Euclidean distance model? | 0.121320344 |

The first exact number is three times the square root of two minus four.
The second is half that number. Both rows are rounded. At the threshold,
equality counts as a fit. The smaller number concerns worst-case overlap.
It does not imply every record above that allowance is ambiguous.

The quadrilateral identity bounds the sum of the squared diagonals by
the sum of the four squared sides in any real inner-product space.
Scaling a planar square attains the best uniform approximation. Averaging
opposite timestamps cancels the clock offsets, even when the competing
models use different offsets. The approximation errors add. A midpoint
record realizes the overlap with common arbitrary offsets. See
`obstruction`, `sharp`, `timing_gap` and `common_record`.

The example concerns direct versus routed measurements. It does not
estimate a curvature scalar. For the classical quadrilateral criterion
and its geodesic hypotheses see [Sato on Berg and Nikolaev, Theorem 1.1](https://www.math.kyoto-u.ac.jp/preprint/2008/08sato.pdf).
[Linial and Magen](https://www.cs.toronto.edu/~avner/papers/least-distortion.pdf)
study multiplicative distortion. Our test uses absolute errors.

## What is identifiable before choosing coordinates?

[MetricRecovery](MetricRecovery.lean) gives necessary and sufficient
conditions for a complete table of one-bit prices and directed timestamps
to fit a reciprocal travel model. All clocks run at the same rate. A
timestamp subtracts the starting site's clock reading from the receiving
site's clock reading at first arrival. It can be negative.

1. A site's timestamp to itself is zero.
2. The directed timestamps obey the triangle inequality.
3. The total times around each triangle through one fixed reference
   site agree in both directions.
4. The price is one common positive multiple of half the round trip.

If these checks pass, half the round trip recovers distance in time
units. Half the forward-minus-reverse difference gives the clock offset
difference. The time and price limits are jointly attainable with direct
links. Distinct sites may have zero separation, so the construction
gives a pseudometric. Any positive choice of speed works with a
compensating price per length. One known positive baseline fixes both.
The noisy interval theorem is exact for one calibrated pair. Other
sites can further narrow the interval. See also the clock-offset and
delay calculations in [RFC 5905, section 8](https://www.rfc-editor.org/rfc/rfc5905.html#section-8).

## From boundaries to a planar price

[PlanarCost](PlanarCost.lean) extends the [rectangle result](CAUSAL_COST.md)
to any nonempty finite set of required readers in the Euclidean plane.
Only one source initially knows the answer. Each fixed delivery carries
one bit to one recipient. Relays may be anywhere. For an n-bit answer
the sum of the delivery lengths is at least n times half the convex
hull perimeter of the readers. Include the source among the readers to
count its location too. Extra sites contribute to cost whenever used.

The geometric proof needs only a bound on how many bits cross each
boundary separating readers. [CausalCost](CausalCost.lean) now exposes
that step independently of the classical proof. For each direction,
the two extreme readers give a lower bound in terms of projected
width. Integrating over half a turn counts every link twice by length.

Lean proves the projection of the convex hull, the angular integral
for one link and the integrated bound. It defines perimeter by the
integral of widths. The [polygon proof](Inverse/Polygon.md) identifies
that integral with a sum of maximal supporting sides for finite input.
The [compact extension](Inverse/Recovery.md) takes the supremum of
inscribed polygon perimeters. The convention counts a segment twice
and a point as zero. Identification with curve length or Hausdorff
measure remains outside the proof. This lower bound need not be attainable.

## What changes with shared entanglement?

[EntangledCut](EntangledCut.lean) bounds the sum of correct-guess
probabilities by the number of possible forward classical transcripts.
The receiver's marginal before delivery is independent of the label.
The file derives these no-signalling conditions for finite real pure
pairs with complete local measurement families. For exact recovery,
an ordinary deterministic injection attains the cardinality limit.

[SpatialLimits](SpatialLimits.lean) makes the distinction quantitative.
Among all equally likely n-bit labels, dropping one classical bit caps
average success at one half. Strictly better success forces at least n
bits. If **each** source-free region containing a reader supports such
a one-way decoding experiment on its entering slots, the same planar
bound follows. The hypothesis is per boundary. The theorem `assisted_iff` shows
that it is equivalent to counting enough entering slots. The choice of
a different code on each boundary does not provide a single protocol.

The distinction is necessary. In `reversed_order` a relay transmits
to the reader first and receives from the source second. There is
enough capacity on every cut to the reader. No local classical
encoding delivers the bit on this schedule. Only the fixed schedule
enters the assisted geometry bound. We have not reduced arbitrary
interactive quantum networks to one-way codes.

With a different resource, sending one half of a shared real Bell pair
after a local operation permits a joint readout of two bits. The
receiver's marginal alone is unchanged. The physical transfer of a
two-level quantum system is essential. See [Matthews on no-signalling codes](https://arxiv.org/pdf/1109.5417)
and [Bennett and Wiesner on dense coding](https://doi.org/10.1103/PhysRevLett.69.2881).

## What changes when a pulse costs energy?

[EnergyCost](EnergyCost.lean) and `heat_of_cost` in SpatialLimits keep
three physical hypotheses separate.

| Experiment | Necessary consequence |
| --- | --- |
| Separate Ohmic pulses, minimum signed voltage margin for either bit, resistance ceiling at the receiver | Each required arrival costs at least duration times squared voltage margin divided by the resistance ceiling. |
| Separate pulses, resistance at least a fixed amount per length, voltage drop at least a fixed current margin times resistance | Multiply a proved bit-distance floor by duration, squared current margin and the resistance per length floor to obtain a heat floor. |
| Reset with a Gibbs bath, deterministic retained record and an explicit entropy balance | Mean heat to the bath is at least thermal energy times packet entropy less retained entropy and residual allowance, with the entire entropy difference measured in nats. |

These bounds use the [resistance library](../../parts/discovery/Discovery/Resistance.lean)
and [relative entropy](ModularGap.lean). The current interpretation
requires a two-terminal model. With only a fixed voltage, increasing
resistance can lower dissipation. Without a noise margin an ideal sign
detector permits arbitrarily small electrical heat. A complete retained
copy removes the ideal positive reset floor, while destroying the last
copy has a different entropy balance. The reset bound is necessary.
It does not supply a finite-bath erasure protocol. The accounts cannot
be added without identifying separate energy flows.

See [Doyle and Snell, Exercise 1.3.11](https://arxiv.org/pdf/math/0001057#page=50),
[Reeb and Wolf on Landauer's principle](https://arxiv.org/pdf/1306.4352)
and [Grover on bit-meters](https://arxiv.org/abs/1401.1059).

## Reproduction

Read PlanarCost, MetricRecovery, CurvatureTest, EntangledCut and EnergyCost
independently, then CausalCost and the joint arguments in SpatialLimits.
Check the strict majority boundary, the direction of the resistance
inequalities and the two distinct error thresholds.

Run from the repository root. The two Python examples use the standard
library with assertions enabled (Python 3.8 or later). The spatial check
prints `EXAMPLES_CHECKED`. The Lean commands need the pinned toolchain
and package dependencies. Build before running either audit.

    lake build Research Discovery
    lake env lean -DwarningAsError=true research/Audit.lean
    lake env lean -DwarningAsError=true parts/discovery/Audit.lean
    python research/observer/check_causal_cost.py
    python research/observer/check_spatial.py

[Examples](check_spatial.py) use numerical integration, small finite
tables and algebraic controls. They are separate from formal checking.
The work does not establish scientific priority or derive spacetime
from information. It has not been tested on physical instruments.
