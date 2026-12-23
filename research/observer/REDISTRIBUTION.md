# Can a conserved redistribution reveal a hidden correlation?

[Redistribution.lean](Redistribution.lean) starts from the same packet
of two real two-level systems and the same energy-conserving exchange
gate as [Interaction](Interaction.lean). We work with mean changes
relative to the incoming state. The mixture weight is between zero and
one and is invisible to the specified local product measurements.

## From a gate to information

1. **Account for both sides.** The center pointer gains half the common
   energy gap times the mixture weight. Each input loses half that gain.
   The proof of `balance` computes all three terms together from the
   actual matrix, including the unaltered input as the reference.
2. **Ask which sensors see it.** Only the difference between the center
   weight and the average of the two outside weights matters. A uniform
   sensor is blind. On equally spaced sites, a linear gradient is also
   blind. A center-only sensor sees the entire pointer change. This is
   the three-point second difference familiar from discrete Laplacians.
3. **Include uncertainty.** For two candidate weights a reading is
   useful for worst-case separation exactly when its predicted change
   exceeds twice its error bound in absolute value. Count those readings.
   The count must exceed the number of missing reports plus twice the
   number that could be corrupted. Equality still permits ambiguity.
   The theorem `distinguish` applies [Resolution](Resolution.lean)
   and [Arrivals](Arrivals.lean) to these specific physical predictions.
   This is a pairwise test with bounded errors on expectations.

## From conservation back to the detector

Start with an arbitrary scalar function of lattice time and position.
Take its negative spatial second difference for the energy perturbation,
a mixed difference for the flux and the negative temporal second
difference for the stress. The shared flux also plays the role of
momentum density. Neighboring differences cancel in both local balance
laws. This is a discrete version of constructing conserved quantities
from a potential. Unit steps and the placement of quantities on sites
and faces are part of the definition.

Switch the potential on at one site. The energy change then occupies
three sites. The theorems `local_balance`, `realizes` and `support`
give a witness with the same weighted energy change as the gate at
every positive integer time, including both losses. Conservation permits
this profile. Many histories could produce it. The gate acts at a
meeting and has no built-in spatial separation. Placing the output
channels at three different sites is additional modeling input.

The same profile is the graph Laplacian of a drive on a three-site
path. [Discovery.Green](../../parts/discovery/Discovery/Green.lean)
already proves summation by parts and the energy inequality for a
resistance network. Their reuse gives a design result. Limit a sensor's
cost by the sum of its squared weight differences along the two edges,
with the same allowance as a unit center sensor. No admissible sensor
beats that fixed sensor in squared response. It works for every mixture
weight. This does not assert a unique optimizer or a real hardware cost.
The more general `matched` theorem requires a supplied graph potential
and bounds a sensor by the response to that potential.

## What gravity would have to add

The [radiating exterior study](RADIATION.md) now checks a second
channel with outgoing radiation and two clocks. It also gives an exact
ambiguity when the energy scale and background are unknown.

If the three energy channels are returned to one location with equal
coupling, the signal cancels exactly. If they are equally spaced on a
line, a known positive gap and spacing let inverse-distance readings
beyond the outer site distinguish any two distinct mixture weights.
The signed change vanishes at weight zero.
The theorems `exterior` and `recover` give the exact signed change and
inverse for a positive gap, known positive spacing and a point beyond
the outer site. We use a positive inverse-distance kernel and suppress
physical conversion constants. Far away, the expression decays like
inverse distance cubed. This is the familiar quadrupole scaling after
total and first moment cancellation. See the
[gravitational multipole expansion](https://www.physics.purdue.edu/~clarkt/Courses/Physics410/Selected%20Lecture%20Notes/Phys410Gravity.pdf#page=13).
The inverse becomes sensitive to small errors at large distance.

This is an assumed static potential relative to a reference. A potential
value is not by itself an operational relativistic observable. We have
neither a causal transport mechanism for the separated outputs nor a
continuum stress tensor, matter equation, positivity theorem or solution
of Einstein's equations. The lattice step is a signed perturbation, not
a standalone nonnegative energy density. The next test would include
the apparatus and transport costs, then compare two reference clocks or
a tidal measurement with the complete conserved source. The earlier
[conditional detector source](PHYSICS.md) alone cannot decide this.

## What recent formalizations contributed

These comparisons refer to the linked revisions checked on December
22, 2026. We used the repository's
pinned Lean 4.28.0 and existing libraries for every proof here. None of
the external repositories was compiled or added as a dependency.

- [OpenAI's Coulomb transport certificate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/CoulombTransport/DualCertificate.lean)
  separates a bound from the conditions for attaining it. See also the
  [September 25 manuscript](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/A-counterexample-to-the-Monge-ansatz-for-the-three-marginal-Coulomb-cost-September-25-2026/paper.pdf).
  This suggested pairing an upper bound with an actual sensor. Our
  bound uses the graph energy inequality, not Coulomb optimal transport.
- [Google DeepMind's continuity and transport module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/PDE/ContinuityTransport.lean)
  supplies a useful continuum comparison. In particular it tests a
  radial scaling example where omitting a Jacobian breaks continuity.
  Our signed lattice calculation avoids assuming a smooth velocity
  through zero density. Their [PaperLib documentation](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/README.md)
  uses Lean 4.36.0 and cautions that some missing results are explicitly
  assumed. One would need an assumption audit and a separate bridge
  from the discrete model before reusing it.
- [Anthropic's invariant subspace project](https://github.com/anthropics/formal-math/blob/9d13dac5bac6f5906b044da4b0d7fb114271117b/isp-hilbert-spaces/README.md)
  separates the [statement](https://github.com/anthropics/formal-math/blob/9d13dac5bac6f5906b044da4b0d7fb114271117b/isp-hilbert-spaces/Statement.lean)
  from the [proof](https://github.com/anthropics/formal-math/blob/9d13dac5bac6f5906b044da4b0d7fb114271117b/isp-hilbert-spaces/Solution.lean). Its infinite-dimensional operator construction does not solve
  the finite sensor problem. The relevant lesson is to test the intended
  statement as well as its axiom list. We checked the integrated theorem
  declarations and also verified that replacing zero total response by
  the energy gap breaks the proof.

For background see [Lostaglio, Korzekwa, Jennings and Rudolph](https://doi.org/10.1103/PhysRevX.5.021001)
on time-translation symmetry and [Chung and Zeng](https://arxiv.org/abs/2109.01324)
on discrete Green functions. These are adjacent methods. We make no
claim of mathematical priority or fundamental physical unification.
