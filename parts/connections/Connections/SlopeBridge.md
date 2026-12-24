# When does a change of clock make the slope constant?

Take y' = k (1 + t^2) y, with y positive throughout the interval.
The factor y suggests measuring log y. Its ordinary slope still varies
as k (1 + t^2). Measure time by T(t) = t + t^3/3, whose derivative
is exactly the factor left over after removing k. Now the slope of
log y per unit of T is k. From t = 0 to t = 1 the clock advances
by 4/3, so multiply the initial state by exp(4k/3). Using the physical
duration 1 instead would miss a third of k in the exponent.
The opening example and the cases under "Where it breaks" are hand
calculations. Lean checks the general conditional statements below.

## What comes from the weighted calculus?

Jane Grossman, Michael Grossman and Robert Katz, *The First Systems
of Weighted Differential and Integral Calculus*, July 1980 printing,
section 2.1 p. 11 and section 2.6 pp. 19-20, supply the input mass
and weighted derivative. For positive continuous density u, the
weighted slope of an observable is its ordinary derivative divided
by u. Here the observable is z(y). Choosing z by separation of
variables and differentiating it use ordinary calculus.

[The proof](SlopeBridge.lean) combines two library results. Given
y' = u(t) k f(y), take a state domain D where f never vanishes and
z' = 1/f. These are the fields of Connections.IsExactChart in
Connections.ExactChart. Assume a differentiable trajectory satisfying
the equation wherever the proof calls for it.

- Connections.SlopeBridge.weighted gives GK.Weight.HasD for z(y)
  with value k at a single valid point. The ordinary slope is u(t) k.
- Connections.SlopeBridge.slope uses GK.Weight.hasD_iff_reparam in
  GrossmanKatz.Weighted. If the cumulative mass T maps onto the real
  line, the ordinary slope of z(y(T inverse(v))) at v = T(t) is k.
- Connections.SlopeBridge.endpoint assumes the trajectory stays in D
  on a closed interval [a,b], a < b, with the derivative also given at
  both ends. The mean value theorem makes z(y) - k T constant. Decode
  z(y(a)) + k (T(b) - T(a)) using a left inverse on D. This needs no
  global clock inverse. For instance u(t) = exp(t) gives
  `T(t) = exp(t) - 1`, which never reaches -1.

## Where it breaks

For f(y) = y, the zero trajectory stays at zero. Every differentiable
state observable then has slope zero, even for k = 1. On the two
nonzero branches, log(abs(y)) has the right derivative but maps
-1 and 1 to the same value. No single decoder can recover both.
Restrict to positive states for exp, or negative states for minus exp.
The proof assumes the branch and solution. It does not find them,
price the transformations, or bound roundoff.

## Replay

Use the gcc-lean-lab root at 4077b705877d992be2b71ff95e32149def436fd5
with Lean 4.28.0 and its lake-manifest.json
(Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365). With the supplement
placed under parts/connections/Connections, run

    lake build Connections.ExactChart GrossmanKatz.Weighted
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/SlopeBridge.lean

Changing plus to minus in just the endpoint conclusion breaks the
final rewrite. To check the mathematics by hand, take constant
weight 1, k = 1, f(y) = y and y(t) = exp(t) from 0 to 1. Subtracting
the clock increment would give exp(-1), but the true endpoint is exp(1).
