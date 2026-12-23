# What can an observer reconstruct?

The answer depends on what survives in the experimental record. A record
of which pairs can be told apart loses information that a calibrated
probability gap retains. Even an exact measurement count constrains the
model only after specifying the allowed measurements and states.

## Recovering the apparatus

[InverseDesign](InverseDesign.lean) asks what can be inferred about a
planar sensor when we know which error radii still allow a distinction.

- With a labelled sensor, each sweep gives the absolute response along
  one known direction. Two coordinate sweeps give the component sizes.
  A third along the unit direction with components 0.6 and 0.8 gives
  their relative sign. Only an overall sign, equivalent to exchanging
  binary outcomes, remains. Any two fixed directions admit an ambiguous
  pair even inside the unit disk. These are full sweeps over error radii,
  not three yes-or-no observations.
- Without labels, sweep the erasure budget at zero noise for a direction
  perpendicular to a line. For a known number of slots this determines
  how many sensors lie on the line. Zero sensors count on every line.
  Rescaling a nonzero sensor preserves these counts.
- For uniform recovery in the plane, at least two readings must remain
  after charging one slot per shared erasure and two per permitted
  corruption per candidate. A direction perpendicular to any one sensor
  makes it silent. [Directional](Directional.lean) connects this bound
  to both the real two-level disk and a two-parameter gravity model.
  For the disk, use physical sensors, nonnegative error radii and
  a prescribed separation greater than zero and at most one.

The three-direction threshold is a planar instance of real phase retrieval.
See [Cahill and coauthors, page 3](https://arxiv.org/pdf/1305.6226#page=3)
for the complement property and earlier work on the minimum count.

## Does E8 win?

[DesignLimits](DesignLimits.lean) compares 240 labelled readings in the
real two-level disk. Repeated settings are allowed. Separation is the
Euclidean distance between pairs of axial probabilities.

At zero error, for any positive separation up to one, recovery is
achievable exactly when erasures plus twice the corruption allowance
total at most 238. The non-packing control design weakX and weakZ in
[PackingDesign](PackingDesign.lean) attains this bound with distinct
directions (`weak_exact`). For the kissing projection with a code vector
as its first axis and a unit orthogonal second axis the corresponding
zero-error limit is 113 (`exact_limit`).

At separation one, absolute probability error at most 0.30, and no
corruption, two perpendicular unit settings repeated 120 times each
tolerate any 119 erasures. Every unscaled orthogonal projection of a
240-point optimal eight-dimensional kissing configuration, including
E8 roots of unit length, fails to guarantee even 83 erasures. In one
axial comparison the squared projections sum to 30. Having 84 gaps
strictly above 0.60 would already exceed 30.

This rules out that projection strategy for this objective. Renormalizing
each projected sensor changes the experiment. The proof does not optimize
all noisy schedules or address packing in eight dimensions.
[Scott's tomography results](https://arxiv.org/abs/quant-ph/0604049)
also illustrate why one must specify the reconstruction criterion.

## What forces the qubit rule?

[BallRule](BallRule.lean) starts with a three-dimensional unit ball of
tests. A response is nonnegative, gives one half at the center and
respects fair mixtures. These hypotheses force the Born trace formula
with a positive semidefinite complex two-by-two state of trace one for
the represented trace-one binary effects. Three fixed axial probabilities
identify every such response. Fewer than three fixed binary expectations
cannot suffice. Each probability is an ideal expectation, not a single
experimental outcome.

The maximum squared probability difference over all tests equals the
squared Euclidean distance between the axial probability triples.
Three such maxima for two states and a reference recover their relative
inner product. This leaves the absolute orientation undetermined.
In contrast, replacing the third coordinate by its cube before converting
it into a probability preserves all equalities for the axial response
and preserves complementary outcomes, yet violates fair mixing.

The test ball, its dimension and the mixture operation are inputs.
[Caves and coauthors](https://arxiv.org/abs/quant-ph/0306179) use frame
functions on generalized measurements. [Chiribella and coauthors](https://arxiv.org/abs/1011.6451)
address a broader reconstruction including purification. This proof
does not derive composition, dynamics or the dimension of space.

## How much gravity is determined?

[HeatBalance](HeatBalance.lean) assumes a four-dimensional frame. Nine
specified lightlike readings and one time-axis reading determine an
arbitrary symmetric quadratic form at one point. With the time reading
fixed, at least nine other fixed scalar contractions are necessary,
even allowing non-lightlike directions. All lightlike measurements alone
leave a multiple of the metric invisible. The clock reading here is a
value of the same form, not a proposed instrument.

The rate theorem assumes normalized area and flux rates converge to
specified curvature and matter contractions with a vanishing calibrated
residual. Together with the stated conservation, Bianchi, compatibility
and connectedness assumptions, this yields the conditional field equation
with a constant term. The converse in rate_iff permits constant sequences.
Existence of these rates is therefore equivalent to the contracted
relation. It supplies no independent microscopic mechanism for gravity.
[Jacobson's argument](https://arxiv.org/abs/gr-qc/9504004) motivates the
question with physical entropy, area and heat assumptions.

## A physical ambiguity with a sharp threshold

[Fuller and inversion](../fuller/FullerRevisit.md) applies the same
measurement error model to two mirror positions of a tetrahedron.
One off-plane distance distinguishes them exactly. Whether a physical
path can connect them is a separate geometric question.

These comparisons identify relevant prior work. They do not establish
scientific priority.
