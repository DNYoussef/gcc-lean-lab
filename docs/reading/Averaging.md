# What survives averaging?

A hidden detail can be irrelevant to a measurement and still matter
when the system moves. These [two questions](../../research/study-index.md)
ask for different kinds of agreement.

## Can one return count certify uniform mixing?

The [four-block question](../../research/orbit-consensus/balanced-block-consensus.md)
starts with 240 sites in four equal blocks. Average first within a block,
then over zero, one, two and three turns of a permutation that returns
every site after four turns. Add up the probabilities of returning to
the starting site, one probability per site. This sum is the trace.

Zero turns already contribute one to the trace. If the total is one,
no other turn can put any site back in its starting block. The four
positions must then visit four different blocks. Every destination gets
probability 1/240, since exactly one of its four predecessors belongs to
the starting block. This is the draft's written argument.

**Try removing the turn average.** Label the sites by three digits
with four, four and fifteen possible values respectively. Block by the
first digit. After the within-block average, just swap the first two
digits. Exactly 60 starting sites can return, each with probability
1/60. The trace is still one. The all-zero site returns with probability
1/60, four times the uniform prediction.

### What OrbitConsensus.lean states

The [actual kernels](../../research/orbit-consensus/e8-joint-observation-boundary.md)
have zero diagonal, so the preceding model cannot represent them.
[OrbitConsensus.lean](../../research/orbit-consensus/OrbitConsensus.lean)
assumes 240 unit vectors in eight dimensions, distinct sites with dot
products at most one half, and a dot-product-preserving permutation
whose square negates the vectors. As the boundary note explains,
replay needs Lean 4.28 and matching compiled Synergetics and Mathlib
dependencies. This companion includes no build log or axiom report.

Under these assumptions, `row_total` counts 60 common orthogonal
neighbors. By `balanced` and `criterion`, any row of the first kernel
gives the same totals as unit weights for every turn-invariant reading.
In `nonlinear` the reading can be any one rule applied to each whole orthogonality row. Try counting rows with two
specified entries both set. Divide either count by 240 for a probability.
Selecting the starting label instead gives weighted count zero versus
one. That label test breaks invariance.

## Can heat flow restart from just the visible temperatures?

The [harmonic initialization draft](../../research/harmonic-initialization/reduced-heat-semigroup.md)
starts the hidden sites at equilibrium for the given visible temperatures.
When does resetting them midway to equilibrium for the new visible
temperatures leave the visible evolution unchanged? It assumes a finite
connected graph with positive edge weights, both kinds of vertices
present and positive diagonal masses. Its proposed test asks whether
the hidden equilibrium stays fixed as the reduced visible system
evolves, for every start. This remains a written theorem target.

**Check a path of three sites.** Use unit edge weights, masses 1, 1, 2
and temperatures 1, 0, -1 in path order. Hide the middle. It starts at
the endpoint mean. Divide each site's net inflow by its mass to get its
rate. The three initial rates are -1, 0, 1/2. The mean of the endpoint
temperatures therefore starts moving at -1/4 while the middle stays
momentarily still.

Applying the same rate rule to the rates gives endpoint second
derivatives 1 and -1/4. If restarting always worked, the initial
endpoint rule with the middle reset to the mean would apply at every
instant. Using -1/4 for the middle rate would give 3/4 and -3/8.
The differences, 1/4 and 1/8, disprove that claim. With all masses one,
the endpoint rates cancel whenever the middle equals their mean.
That mean stays fixed, so restarting works on this path.
