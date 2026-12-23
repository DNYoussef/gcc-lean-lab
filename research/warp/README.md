# What changing the frame buys a warp shell

Research note, 2026-12-19. Use c = G = 1, signature (-,+,+,+) and a fixed
length unit for radius. These are checks on supplied equations. They do
not establish a realizable spacetime, matter source or propulsion system.

## A wall cost we can check exactly

In [Alcubierre's metric](https://arxiv.org/abs/gr-qc/0009013) take the
motion along x. Write r for distance from the moving center and v for
its instantaneous coordinate speed. The line element is

    ds^2 = -dt^2 + (dx - v f(r) dt)^2 + dy^2 + dz^2.

For the normal observers on these flat slices, the Hamiltonian constraint
gives 16 pi rho = R + (tr K)^2 - K_ij K^ij. Here R = 0. Up to a common
sign, Kxx = -v fx, Kxy = -v fy/2, Kxz = -v fz/2, and the other independent
entries vanish. The result is rho = -v^2 (fy^2 + fz^2)/(32 pi).
[Lobo and Visser, Eq. 13](https://arxiv.org/pdf/gr-qc/0406083) integrate
over the angles. For a spherical wall between radii a and b, its
contribution to their Eulerian volume integral is -v^2 J/12, where

    J = integral from a to b of r^2 f'(r)^2 dr.

This specific slice integral differs from total spacetime mass, an engine
power requirement and an observer-independent energy. The source formula
and angular reduction enter from relativity. Lean starts from scalar data.

[Wall.lean](Wall.lean) assumes 0 < a < b. The profile has values 1 and 0
at those radii. Its derivative is continuous on the closed interval.
Lean requires two-sided differentiability even at the two endpoints
for the supplied profile before any extension by constant plateaus.
No monotonicity assumption is needed. Put k = ab/(b-a).

    J = k + integral from a to b of (r f'(r) + k/r)^2 dr.

* Warp.decompose proves the identity by the fundamental theorem of calculus.
  The difference between the two integrands has primitive -2 k f + k^2/r.
* Warp.sharp proves J >= k and supplies the optimizer f(r) = k/r - k/b.
  [Bobrick and Martire, Appendix A.3](https://arxiv.org/pdf/2102.06824)
  already derived the reciprocal family on an unbounded exterior.
  Our finite interval result includes the exact excess and both endpoints.
  The optimizer has nonzero slopes at both faces. Extending with constant
  plateaus introduces corners. Attainment for that smooth matching problem
  does not follow. At fixed a, narrowing the wall sends k to infinity.
* Warp.geometric_action uses [our GK definitions](../../parts/gk/GrossmanKatz/Base.lean).
  In t = log r the generated derivative is r f'(r). The cost density
  in t is r times the square of that derivative, since dr = r dt.
  Lean proves the weighted GK integral equals the same k plus the same
  excess. Dropping r changes the question.

A practical test for a simulator uses a = 1, b = 2. The reciprocal profile
costs 2 and the straight ramp costs 7/3. Display the excess, and compare
quadrature on radius and log radius grids. The reciprocal integrand is
4/r^2. One midpoint panel returns 16/9, below the exact minimum. Flag a
contradiction only if the estimate plus a justified error bound is below 2.

## What a different geometry would have to do

[Frames.lean](Frames.lean) works in an orthonormal frame with the displayed
K components as input. Warp.threshold says that nonnegative normal energy
requires and suffices for R >= v^2 (fy^2 + fz^2)/2 with these components
held fixed. The same threshold applies to an alternative geometry only
under that restriction on the orthonormal components of K. Changing
those components can change the threshold. Choosing R and K freely
does not ensure that the remaining
Einstein equations or matter equations hold. Warp.zero_trace proves that
a flat slice with vanishing trace of K still has nonpositive normal energy.
[Natario](https://arxiv.org/abs/gr-qc/0110086) constructs zero-expansion
examples, so rear expansion is a poor defining test for the effect.

For axial coordinate speed u the metric divided by dt^2 gives
(u - v f)^2 - 1. Warp.frame_checks checks the timelike central trajectory,
the outgoing null root u = v f + 1 and the sign outside for v > 1.
It also checks negative flat-slice energy at nonzero transverse gradient
in that regime. Warp.stationary proves that a continuous forward wall
has a point where u - v = 0 under these conditions. This is instantaneous
and axial. Global causal structure needs more than this sign test.

[Van Den Broeck](https://arxiv.org/abs/gr-qc/9905084) changes the geometry
to accommodate a large interior while reducing the exterior scale. The
example still carries negative energy. [Pfenning and Ford](https://arxiv.org/abs/gr-qc/9702026)
find restrictive thickness scales under local quantum inequality
assumptions. Those estimates depend on the geometry and sampling regime.

## Positive energy, material support and steering

[Lentz](https://arxiv.org/abs/2006.07125) proposes positive-density
superluminal solitons. [Santiago, Schuster and Visser](https://arxiv.org/abs/2105.03079)
explain why one observer family cannot certify the weak energy condition
and derive null energy violations under their assumptions. Even for
subluminal motion, energy conditions and stable evolution are distinct
tests. [Clough, Dietrich and Khan](https://arxiv.org/abs/2406.02466)
simulate collapse given a prescribed matter model.

[Fuchs et al.](https://arxiv.org/pdf/2405.02709) report numerical energy
condition checks for a constant subluminal velocity shell with positive
ADM mass. [Barzegar, Buchert and Vigneron, Error 18 and Appendix B](https://arxiv.org/pdf/2602.16495)
dispute the hydrostatic construction, specifically satisfaction of the
Tolman-Oppenheimer-Volkoff equations. Treat this configuration as disputed.
A useful replication would evaluate the differential residual and both
boundary conditions before interpreting plots of energy conditions.

The most concrete next target here is a **subluminal radiating shell**.
[Le, Eq. 2.10](https://arxiv.org/pdf/2606.22531) studies timelike shells
with a flat cavity and Kinnersley photon-rocket exterior. In the dipole
emission model the exterior mass fraction is at most exp(-3 L), where L
is accumulated exterior velocity-space path length. Saturating burns
achieve equality under the paper's conditions. This differs from the
cavity center motion. The paper reports growing modes for self-similar
shells under fixed ambient geometry and coefficients. Its factor 3 is
specific to the radiation pattern.

Let p and q be signed changes of exterior rapidity on two monotone
collinear legs.
Define B(p) = exp(-3 abs(p)). Warp.composition shows GK geometric
addition multiplies their upper bounds, giving at most B(p+q). Each
leg's actual fraction uses the mass at that leg's start. With positive
masses their product is the final-to-initial fraction, equal to B(p) B(q)
only if both legs saturate. For p > 0 and q < 0, Warp.reversal proves

    log(B(p) B(q)) = log(B(p+q)) - 6 min(p,-q).

Lean proves the strict penalty between the upper bounds. If each leg
obeys the cited bound, a nonzero out-and-back trip must finish with less
exterior mass than it started with. That physical inference assumes the
paper's model. Lean does not derive the junction conditions or certify
a burn. [Le's separate elastic-shell study](https://arxiv.org/abs/2605.25417)
finds that elastic response can reverse signs of tidal and clock effects
in weak gravity and slow rotation. Geometry alone misses that distinction.

## Hypotheses for the next experiments

1. Use reciprocal radius s = 1/r. The same radial integral becomes the
   ordinary squared-gradient integral from 1/b to 1/a. Linear interpolation
   there should give a stable reference for smooth matched profiles.
   Test convergence under endpoint smoothing while also recording peak
   second derivative. A small energy gap may hide severe local curvature.
2. Compare bend penalties in exterior velocity space with a cavity clock
   observable after specifying material stress. Hold endpoint rapidity
   and elapsed exterior time fixed. Reversals separate path length from
   displacement. Different material laws could break any simple ordering
   by clock shift. The two shell papers use different assumptions.
3. Both checked models admit an exact excess over an endpoint bound.
   The radial model uses a squared residual, the two-leg model uses excess
   path length. Share plotting and residual checks while keeping their
   measures, units and physical meanings distinct.

## Reproduction

Use the lab's Lean 4.28 and pinned Mathlib. From the repository root,
build both GrossmanKatz.Base and GrossmanKatz.Geometric through their
library, along with the wall and frame modules. Run each check separately.

    lake build GrossmanKatz WallResearch Research
    lake env lean research/warp/Wall.lean
    lake env lean research/warp/Frames.lean
    lake env lean research/warp/WarpAdvance.lean

Each file prints the axioms of its main results. Expect only propext,
Classical.choice and Quot.sound. The standalone proof files are outside
the default build. Treat the physical interpretation above as a reading
of the linked literature and conditional mathematics.
