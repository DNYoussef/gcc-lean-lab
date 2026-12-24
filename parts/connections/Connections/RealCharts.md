# What happens when the step is zero?

Encode a state, leave its coordinate unchanged, then decode it.
If this changes the state, a shorter time step cannot fix the round
trip itself. This check needs no trajectory or comparison data.

## A round trip can flip the sign

An internal numerical experiment used an offset of 1e-10. We give
its scalar rule here so the counterexample is self-contained. The
proof allows any nonnegative offset less than one and concerns the
scalar maps before any further weighting.
Add it to the magnitude,
take the natural logarithm and multiply by the original sign. Assign
zero to zero. To decode, exponentiate the coordinate's magnitude and
multiply by the coordinate's sign, again mapping zero to zero.

- Zero and one minus the offset both encode to zero. No decoder can
  undo this encoding on the whole real line ([collision](RealCharts.lean#L17)).
- When the shifted magnitude lies strictly between zero and one,
  its logarithm is negative. Either sign of nonzero input comes back
  with the opposite sign ([smallPositive and smallNegative](RealCharts.lean#L24-L34)).
  By hand, a half with offset one quarter returns negative four
  thirds. The shifted magnitude is three quarters, and exponentiating
  the absolute logarithm gives its reciprocal. The linked proofs check
  the sign only.
- A negative input whose shifted magnitude exceeds one comes back
  as the input minus the offset ([largeNegative](RealCharts.lean#L35)).
  With zero offset that branch does round-trip.

The slope also matters. For a negative input, differentiate the negative
of the logarithm of the offset minus the input. The two negative signs
cancel. The denominator is magnitude plus offset ([negativeSlope](RealCharts.lean#L43)).
Using signed input plus offset would give the wrong derivative.

Suppose an ordinary step leaves the state unchanged and the transformed
step adds zero. Their affine blend equals the input exactly when the chart
weight is zero or that input round-trips ([blendTest](RealCharts.lean#L56)).
This assumes the stages are defined. Multiplication by a zero time step
does not rescue an undefined stage.

## A reversible alternative

We use the standard signed log1p/expm1 pair and claim no priority.
Take the logarithm of one plus the magnitude and restore the input sign.
Decode by exponentiating the magnitude, subtracting one, then restoring
the coordinate sign. These maps are inverses in both directions
([physical and coordinate](RealCharts.lean#L65-L84)). Every blend now passes
the [zero-step check](RealCharts.lean#L87).

Divide the physical velocity by one plus the physical magnitude to get
the transformed velocity. Both one-sided derivatives at zero equal one.
The [derivative and chain rule](RealCharts.lean#L91-L122) include that case.
For a coupled system, decode every component before evaluating the
physical field, then apply each component's factor to its own velocity.
This instruction follows component by component from the scalar result.

## What the scale provides

The [scale definition](RealCharts.lean#L85) packages the decoder as an
equivalence from real coordinates to physical reals. Its inverse reads
the coordinate, as in [Connections.hasD_of_isExactChart](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/parts/connections/Connections/Generated.lean#L59-L68).
That theorem additionally requires the coordinate derivative times the
physical field to be one on the specified domain. Here this occurs for
the scalar field one plus the magnitude. Reversibility alone implies
no such constant slope for a general field.

All statements concern exact real arithmetic. They provide no bound on
roundoff, numerical order at a sign crossing, stability, or preservation
of chaotic behavior. The public generated-calculus theorem is context,
not a dependency of this file.

With Lean 4.28.0 and Mathlib revision
8f9d9cff6bd728b17a24e163c9402775d9e6a365, run

    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/RealCharts.lean
