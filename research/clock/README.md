# Reciprocal clock loop

The squared coframe on page 4 of Warp-Joint-Optimization.pdf is the input.
At a fixed spatial point an ideal stationary detector measures the local
lapse times the coordinate time. The spatial length here is the positive
term in the coframe, before expanding the square.

ClockLoop.lean uses Lean 4.28 and Mathlib alone. Run from the repository root.

    lake env lean research/clock/ClockLoop.lean

## Scope

* future and from_metric start with the scalar null and future equations
  at paired points. The two pulses are launched together along the same
  stationary guide, with equal optical density and opposite signed tilt
  density. Reverse traversal is already pulled back to the forward
  parameter. The proof assumes this pairing. It does not derive a ray
  trajectory or model a guide, scattering, delays or backreaction.
* reciprocal cancels any common integrable optical density. reverse
  exchanges the pulses. offset retains twice the change of a time
  offset along a leg. closed_offset removes it when endpoints match.
  piecewise_offset allows any finite collection of legs whose end
  offset values match start values under a permutation. Derivatives
  may jump at corners. These are conditions on pulled-back functions.
  Only a single-valued time change with unchanged time normalization
  is being compared here.
* rectangle varies the height of the loop in CLOCK.md. chi takes
  squared radius, and q1 through q4 are independent integrable optical
  densities, one per leg. At height 21, plateaus proves twenty times the difference
  of inner and outer tilts. This holds for arbitrary wall tapers because
  the vertical connectors have zero horizontal derivative. Constant
  tilt including zero gives zero delay. At height 5, cavity gives zero
  for any exterior tilt. The paths and horizontal rates
  are supplied in coordinates. The proof does not certify the physical
  size of the apparatus or the regularity of a candidate wall.
* selected gives one tenth of a meter of geometric time for the specified
  orientation at a mass length of one meter. detector converts this to
  between 0.31042986 and 0.31042987 ns using exactly the rounded input
  lapse 0.93064533. The interval bounds the arithmetic at that input.
  It does not bound the error of the lapse estimate. The plateau and
  lapse inputs have no proved link here to the stress certificates.

A nonzero difference between two arrivals supplies no comparison against
a reference geometry, mass saving, stability, material or transport result.
For comparisons, hold fixed the physical supports and clocks, exterior
normalization, and target. A static zero-tilt reference cannot realize
this nonzero target.
