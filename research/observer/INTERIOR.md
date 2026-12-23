# What the exterior leaves out

[Shell](Shell.lean) adds a fixed-radius source to the [outgoing model](RADIATION.md).
The cavity has flat spacetime. The source material, equipment, stored
energy and surface stresses are on an ideal spherical surface. Emitted
radiation carries energy and stress through the exterior. The radius is fixed, so pressure
does no area work. The calculation uses geometric units and mean energies.

## What the boundary requires

We use [Israel's junction law](https://doi.org/10.1007/BF02710419) with a
normal pointing toward increasing radius on both sides. Compare equations
14 and 15 of [Mann, Nagle and Terno](https://arxiv.org/pdf/1801.01981#page=3)
at zero radial velocity and acceleration. This imports a standard surface
law. Lean checks its consequences in coordinates, using the connection and
Einstein tensor of [Radiation](Radiation.lean). It does not construct a
distributional manifold or prove the junction law itself.

The shell clock runs at the positive square root of one minus twice
the exterior mass divided by radius. The inner retarded clock is the
proper clock there. The surface has the same angular metric on both sides.
The jumps in the time and angular curvatures determine the required
surface energy and pressure. The proper energy exceeds exterior mass
by the square of proper energy divided by twice the radius. As a result,
the outgoing energy at infinity equals the local energy loss multiplied
by the average of the initial and final clock factors. This is an exact
endpoint identity. The instantaneous loss agrees with the local radiation
flux after converting the time rate as well.

**The old conversion rule has a cost.** If the pointer and all other
stores stay fixed after the gate, a bound shell cannot turn a local unit
of released energy into a full unit at infinity. The binding change must
be funded. This rules out that interpretation of the earlier example.

## A conditional source that pays for the difference

Take radius eight and let exterior mass fall from three to two with the
same cumulative cubic profile. **Eleven is the shortest positive whole
number of retarded time units that passes the pressure test.** The
integrated pressure must stay below or equal to the proper energy in
magnitude, the dominant energy condition for this surface.

- `ten_fails` tests the midpoint. Every positive duration up to and
  including ten violates the bound there.
- `eleven_suffices` bounds the required pressure at every phase for
  every duration of eleven or longer. `safe_pulse` also checks the
  actual mass derivative. The earlier 32-unit guarantee still holds.
- `whole_duration` combines the two results for positive integer
  durations. The exact cutoff between ten and eleven remains open.
  The unit and the prescribed cubic shape matter. The result supplies
  no universal lower bound on the lifetime of a physical source.

The theorem `inventory` uses the very same family as `Pulse.invisible`.
The exterior background is a bookkeeping parameter, distinct from the
rest energy measured on the shell. Initial proper energy is four.
Material and apparatus each cost a quarter. The input scale ranges from
one to two. The pointer keeps all but one unit of that scale, as in
`Pulse.gate_budget`. During the pulse a fraction of the remaining unit
is spent. A quarter of the spent amount stays as heat. A reserve initially
equal to three and a half minus the input scale supplies both the heat
shortfall and the binding correction. Its draw increases and never exceeds
the reserve. The heat fraction is illustrative. All these states have
the same exterior history, hence the same required surface stresses at
fixed radius. Stress measurements alone cannot distinguish them.

This is an aggregate surface source. We prescribe the stress, heat and
conversion schedule. No material equation of state, active support
mechanism, finite thickness, stability, microscopic coupling or actual
engine is supplied. No separate unexplained external support power is
included. A device requiring it would need a different ledger.

## Which observations count?

[Ambiguity](Ambiguity.lean) reuses [GlobalRecovery](GlobalRecovery.lean).
For deterministic exact data and a nonempty set of possible answer values,
a total decoder exists precisely when the answer
survives all permutations preserving the record. Swapping a pair proves
necessity of distinguishing them. These permutations are mathematical
relabelings and may fail to be physical symmetries.

In finite-dimensional real linear models, restrict the target to the
space of invisible input changes. The dimension of its image is the exact
minimum number of unrestricted scalar linear calibrations. The proof
constructs sensors by projecting target values onto that image. A proposed
sensor set works exactly when every change missed by both records leaves
the target unchanged. This is classical linear estimability and rank-nullity.
See [Searle on estimable functions](https://ecommons.cornell.edu/handle/1813/32309).
This does not count bits, trials or costs, or guarantee the ideal sensors
can be built.

- For the ideal mass history a weighted sum of input and exterior
  background works exactly when the two weights differ. Measuring total
  initial mass again adds nothing. The theorem uses the normalized pulse
  coordinate and exact readings, with the conversion schedule fixed.
- In a network of independent copies, suppose positive edges directly
  reveal differences of normalized parameters. Constant local responses
  are allowed. Every component must have at least one response with
  distinct endpoints, and this suffices. The allowed response tables
  coincide for the restricted rebit and algebraic gravity families by
  [UnifiedProbe](UnifiedProbe.lean). The comparison channel is assumed.
  This is not a network of independently varying cosmological constants
  within one conserved spacetime.
- For cumulative emitted energy with known zero baseline, use its value,
  slope and second derivative. The old Discovery calibration invariant
  identifies fractional phase anywhere strictly inside the cubic pulse,
  even with unknown positive multiplicative gain and clock scaling.
  On the first half only, all three inputs are positive. Applying the
  published library's multiplicative error criterion distinguishes
  one quarter from one third at two percent error per component. At
  three percent the two can have exactly the same measured triple.
  [Protocol](../../parts/discovery/Discovery/Protocol.lean) now also
  gives the repeated-trial answer in `Ambiguity.repeat_test`. For
  two percent error, guaranteed distinction requires one more trial
  than the shared erasure budget plus twice the allowed outliers per
  explanation. With one erasure and one outlier, four trials suffice
  and three can fail. At three percent, the two explanations can
  agree through every finite number of trials. This describes repeated
  trials at a fixed phase with separately admissible gain and clock
  scale on each trial. A changing phase poses a different problem.
  This model does not include offsets, correlated derivative errors
  or a procedure for estimating derivatives from samples. Phase recovery
  leaves the hidden detector ambiguity intact.

Run `lake build Research Discovery` and `lake env lean -DwarningAsError=true research/Audit.lean`.
The separate [SymPy check](shell_check.py) computes the jumps in polar
angle and tests the energy and measurement examples.
